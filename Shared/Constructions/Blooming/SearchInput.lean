import Blooming.SearchParse
import ConvexUnfolding.Machines.RegisteredPairMaps

namespace Bloom.Search.Binary
open Complexity Bridge ConvexUnfolding.SectionE.RegisteredPairMaps
variable {n : Nat}

abbrev Tuple := Fin 3 → ℚ
def triple (p : Tuple) := (List.finRange 3).flatMap (fun i => Target.scalar (p i))

theorem triple_read (p : Tuple) (w : Word) :
    readMany scalar 3 (triple p ++ w) = (p,w) :=
  many_read scalar Target.scalar scalar_read p w

def faceWord (x : Tuple × ℚ) := triple x.1 ++ Target.scalar x.2

def readFace (w : Word) : (Tuple × ℚ) × Word :=
  let x := readMany scalar 3 w
  let y := scalar x.2
  ((x.1,y.1),y.2)

theorem readFace_ok (x : Tuple × ℚ) (w : Word) :
    readFace (faceWord x ++ w) = (x,w) := by
  simp only [readFace,faceWord,List.append_assoc,triple_read,scalar_read]

def hingeWord (x : Face n × Tuple) := Target.natural x.1.val ++ triple x.2

def readHinge (n : Nat) (w : Word) : (Face n × Tuple) × Word :=
  let x := number w
  let y := readMany scalar 3 x.2
  ((⟨min x.1 n,by omega⟩,y.1),y.2)

theorem readHinge_ok (x : Face n × Tuple) (w : Word) :
    readHinge n (hingeWord x ++ w) = (x,w) := by
  simp only [readHinge,hingeWord,List.append_assoc,number_read,triple_read]
  exact Prod.ext (Prod.ext (Fin.ext (min_eq_left (Nat.le_of_lt_succ x.1.isLt))) rfl) rfl

structure Raw (n : Nat) where
  planes : Face n → Tuple × ℚ
  joints : Fin n → Face n × Tuple

def Raw.data (a : Raw n) : Table n
  | .inl (f,i) => (a.planes f).1 i
  | .inr (.inl f) => (a.planes f).2
  | .inr (.inr (j,i)) => (a.joints j).2 i

def Raw.parent (a : Raw n) (j : Fin n) := (a.joints j).1

def extract (p : Packet n) : Raw n where
  planes f := (fun i => p.data (.inl (f,i)),p.data (.inr (.inl f)))
  joints j := (p.tree.parent j,fun i => p.data (.inr (.inr (j,i))))

theorem data_extract (p : Packet n) : (extract p).data = p.data := by
  funext i
  rcases i with ⟨_,_⟩|(_|⟨_,_⟩) <;> rfl

def tail (p : Packet n) :=
  (List.finRange (n+1)).flatMap (fun f => faceWord ((extract p).planes f)) ++
    (List.finRange n).flatMap (fun j => hingeWord ((extract p).joints j))

def parseTail (n : Nat) (w : Word) : Raw n :=
  let x := readMany readFace (n+1) w
  let y := readMany (readHinge n) n x.2
  ⟨x.1,y.1⟩

theorem parseTail_ok (p : Packet n) : parseTail n (tail p) = extract p := by
  have h := many_read (readHinge n) hingeWord readHinge_ok (extract p).joints []
  rw [List.append_nil] at h
  simp only [parseTail,tail,many_read readFace faceWord readFace_ok (extract p).planes,h]

def parse (w : Word) : Σ m, Raw m :=
  let a := number w
  let b := number a.2
  let n := min (Controller.value (firstWord w)) w.length
  ⟨n,parseTail n (skip (min b.1 w.length) b.2)⟩

theorem first_natural (k : Nat) (w : Word) :
    Controller.value (firstWord (Target.natural k ++ w)) = k := by
  have h : Target.natural k ++ w =
      pairWords (Controller.field (k.log2+1) k) w := by
    simp [Target.natural,pairWords,Controller.length_field,field_eq]
  rw [h,firstWord_pair,Controller.value_field _ _ Nat.lt_log2_self]

theorem point_size (vs : List Target.PointQ) :
    vs.length ≤ (vs.flatMap Target.point).length := by
  induction vs with
  | nil => exact Nat.le_refl _
  | cons p vs ih =>
    rw [List.length_cons,List.flatMap_cons,List.length_append]
    have h : 1 ≤ (Target.point p).length := by
      simp only [Target.point,Target.scalar,List.length_append,List.length_cons]
      omega
    omega

theorem parse_ok (d : Target.Drawing n) :
    parse d.word = ⟨n,extract d.packet⟩ := by
  have a := Nat.le_trans (drawing_header d).1 (drawing_header d).2
  have h :
      d.word = Target.natural n ++ (Target.natural d.vertices.length ++
        (d.vertices.flatMap Target.point ++ tail d.packet)) := by
    simp only [Target.Drawing.word, Target.code, List.append_assoc]
    rfl
  have b : d.vertices.length ≤ d.word.length := by
    have e := point_size d.vertices
    rw [h]
    simp only [List.length_append]
    omega
  unfold parse
  have r := congrArg number h
  rw [number_read] at r
  rw [r]
  simp only [number_read,min_eq_left b,skip_read]
  have first := congrArg (fun x => Controller.value (firstWord x)) h
  simp only [first_natural] at first
  rw [first,min_eq_left a,parseTail_ok]

end Bloom.Search.Binary
