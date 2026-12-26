import VertexDecision.UniversalRunAssembly

open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision VertexDecision.Universal

namespace VertexMachine.UniversalRun
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

variable {A B : Type} {w : A → Word} {u : B → Word}

open VertexDecision.Tilt VertexDecision.Ten VertexDecision.Universal.Stock
open Param (constant negQ)
variable {L : A → ℚ} {m i : A → ℕ}

def faceName {m : ℕ} : Piece m → Word
  | .inl b => [false,b]
  | .inr (j,i) => true :: j :: Binary.number i.val

theorem face_unique {m : ℕ} : Function.Injective (@faceName m) := by
  have inj : Function.Injective Binary.number := by
    intro a b h
    have s := Binary.number_ok a []
    rw [h,Binary.number_ok] at s
    exact (congrArg Prod.fst (Option.some.inj s)).symm
  rintro (a|⟨j,i⟩) (b|⟨s,k⟩) <;> simp [faceName,inj.eq_iff,Fin.ext_iff]

def boundary (L : ℚ) (m : ℕ) : Piece m → List P2
  | .inl false => ((List.finRange 10).map (base L)).reverse
  | .inl true => receiver L
  | .inr (j,i) => (polygon L j m i.val).reverse

theorem boundary_exact (L : ℚ) (m : ℕ) (p : Piece m) :
    (boundary L m p).map real2 = rim L m p := by
  rcases p with (_|_)|⟨j,i⟩ <;> simp [boundary,rim,vertices]

def faceRecord (L : ℚ) (m : ℕ) (p : Piece m) :=
  pairWords (faceName p) (outline (boundary L m p))

def linkRecord (L : ℚ) (m : ℕ) (e : Tie m) :=
  pairWords (pairWords (faceName ((graph m).left e)) (xy (outgoing L m e)))
    (pairWords (faceName ((graph m).right e)) (xy (incoming L m e)))

def recordAt (L : ℚ) (m : ℕ) (j : Bool) (i : Fin (m+3)) :=
  pairWords (faceRecord L m (.inr (j,i))) (linkRecord L m (some (j,i)))

def branch (L : ℚ) (m : ℕ) (j : Bool) :=
  encodeList ((List.finRange (m+3)).map (recordAt L m j))

def printKit (L : ℚ) (m : ℕ) :=
  pairWords (faceRecord L m (.inl false)) (pairWords (faceRecord L m (.inl true))
    (pairWords (linkRecord L m none) (pairWords (branch L m false) (branch L m true))))

theorem reversed {s : A → List P2} (h : Fast w fun x => outline (s x)) :
    Fast w fun x => outline (s x).reverse :=
  Rows.rev (l:=s) (c:=fun _ => xy) h

theorem sideT (h : Qval w L) (j : Bool) : ReadPoint w fun x => sidePin (L x) j :=
  baseT h (if j then 3 else 1)

section

variable {a : ∀ x, Fin (m x+3)}

theorem nextT (j : Bool) (b : Len w m) (k : Len w fun x => (a x).val) :
    Fast w fun x => faceName (node (m x) j ((a x).val+1)) := by
  have plus := k.add (Len.const 1)
  have cond := eqNat plus (b.add (Len.const 3))
  refine (cond.branch (Fast.const [false,false])
    ((Fast.const [true,j]).cat (emitNat plus))).change fun x => ?_
  simp only [node,decide_eq_true_eq]
  split_ifs <;> first | rfl | omega

theorem arriveT (j : Bool) (h : Qval w L) (b : Len w m) (k : Len w fun x => (a x).val) :
    ReadPoint w fun x => incoming (L x) (m x) (some (j,a x)) := by
  have cond := eqNat (k.add (Len.const 1)) (b.add (Len.const 3))
  refine (cond.branch (sideT h j) (Fast.const (xy (0,0)))).change fun x => ?_
  simp only [incoming,decide_eq_true_eq]
  split <;> rfl

theorem recordT (j : Bool) (h : Qval w L) (b : Len w m) (k : Len w fun x => (a x).val) :
    Fast w fun x => recordAt (L x) (m x) j (a x) := by
  have label := (Fast.const [true,j]).cat (emitNat k)
  have face := reversed (s:=fun x => polygon (L x) j (m x) (a x).val) (polygonT h b k j)
  exact (label.pair face).pair
    ((label.pair (pinT h b k j)).pair ((nextT (a:=a) j b k).pair (arriveT (a:=a) j h b k)))

end

theorem branchT (j : Bool) (h : Qval w L) (b : Len w m) :
    Fast w fun x => branch (L x) (m x) j :=
  Rows.transform (enum (b.add (Len.const 3))) (d:=fun x => recordAt (L x) (m x) j)
    fun t i e k => recordT (a:=i) j (h.via t e) (b.via t e) k

theorem printKitT (h : Qval w L) (b : Len w m) : Fast w fun x => printKit (L x) (m x) := by
  have low := reversed (s:=fun x => (List.finRange 10).map (base (L x)))
    (fixedT (List.finRange 10) (fun x => base (L x)) (baseT h))
  let middle := linkRecord 0 0 none
  exact ((Fast.const [false,false]).pair low).pair
    (((Fast.const [false,true]).pair (receiverT h)).pair
      ((Fast.const middle).pair ((branchT false h b).pair (branchT true h b))))

end
end VertexMachine.UniversalRun

