import VertexMachine.PrintChart
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR DiskSection
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false

open Board (sum prod Small)
open Param (constant)
open DiskMap
namespace Print
variable {A B : Type} {w : A → Word} {u : B → Word}

def rowVec (l : List Alg.P) := encodeList (l.map xyz)

abbrev Walls (w : A → Word) (r : A → Alg.Rows) := Rows w r (fun _ => rowVec)

theorem pick {a b : A → Alg.P} {r : A → Alg.Rows} (s : QXYZ w a) (t : QXYZ w b)
    (h : Walls w r) : Rows w (fun x => Alg.pickRow (r x) (a x) (b x)) (fun _ => xyz) := by
  apply chooseCode (z:=fun _ => []) h (Fast.const [])
  intro B v j l e hl
  have hl' : Rows v l (fun _ => xyz) := hl
  have ha := Rows.member hl' (fun _ => xyzInj) (fun y => a (j y)) ((toCode s).via j e)
  have hb := Rows.member hl' (fun _ => xyzInj) (fun y => b (j y)) ((toCode t).via j e)
  exact (band ha hb).change fun _ => by simp

def pairQ (v : Alg.Q × Alg.Q) := pairWords (ratWord v.1.val) (ratWord v.2.val)

def parts (a b : Alg.T) : Option Alg.P → Alg.Q × Alg.Q
  | some z => (Alg.rise a b (Alg.read z),Alg.Q.read 0-Alg.orient a b (Alg.read z))
  | none => (Alg.Q.read 1,Alg.Q.read 0)

theorem coefficients {a b : A → Alg.T} {r : A → List Alg.P} (s : Vals w a) (t : Vals w b)
    (h : Rows w r (fun _ => xyz)) :
    Fast w (fun x => pairQ (Alg.weight (a x) (b x) (r x))) := by
  have z := findCode h (out:=fun x i => pairQ (parts (a x) (b x) i))
      (p:=fun x p => (Alg.orient (a x) (b x) (Alg.read p)).nz)
  have f : ∀ {B : Type} {v : B → Word} (j : B → A) (i : B → Alg.P),
      Fast v (fun y => w (j y)) → Fast v (fun y => xyz (i y)) →
      V v (fun y => Alg.orient (a (j y)) (b (j y)) (Alg.read (i y))) :=
    fun j i e p =>
      orient (a:=fun y => a (j y)) (b:=fun y => b (j y)) (c:=fun y => Alg.read (i y))
        (s.via j e) (t.via j e) (fromCode p)
  apply Fast.change (z (fun j i e p => neZero (f j i e p))
    (Fast.const (pairQ (Alg.Q.read 1,Alg.Q.read 0))) (fun j i e p =>
      (rise (a:=fun y => a (j y)) (b:=fun y => b (j y)) (c:=fun y => Alg.read (i y))
        (s.via j e) (t.via j e) (fromCode p)).pair (subQ (constant 0) (f j i e p))))
  intro x
  unfold Alg.weight
  cases (r x).find? (fun p => (Alg.orient (a x) (b x) (Alg.read p)).nz) <;> rfl

theorem detect {a b c : A → Alg.T} {r : A → List Alg.P} (s : Vals w a) (t : Vals w b)
    (h : Rows w r (fun _ => xyz)) (v : Vals w c) :
    V w fun x => Alg.detect (a x) (b x) (r x) (c x) := by
  have g := coefficients s t h
  unfold pairQ at g
  exact addQ (mulQ (left g) (orient s t v)) (mulQ (right g) (rise s t v))

namespace Chart
variable {z : A → Alg.Frame} {r : A → Alg.Rows}

theorem seam (a : Chart w z) (s : Walls w r) : Small w fun x => (z x).seam (r x) := by
  apply firstSmall
  intro j
  apply allSmall (List.finRange 3)
  intro k
  let i := DiskSection.Chart.seamIndex k
  have p := a.origin i
  have q := a.origin (next i)
  exact neZero (detect p q (pick p q s) (a.panel j i (constant 1)))

theorem draw (a : Chart w z) (s : Walls w r) {t : A → ℚ} (b : Qval w t) (i : Option Index) :
    QXYZ w fun x => (z x).draw (r x) (t x) i := by
  cases i with
  | some i =>
    exact chooseXYZ (a.seam s)
      (p:=fun j x => Alg.output ((z x).panel j i (z x).t)) (fun j => a.panel j i a.t)
  | none =>
    exact chooseXYZ (a.seam s)
      (p:=fun j x => Alg.output ((z x).top j ((z x).tipIdx j (t x)) (t x)))
      (fun j => chooseXYZ (a.tip j b)
        (p:=fun k x => Alg.output ((z x).top j k (t x))) (fun k => a.top j k b))

end Chart
end Print

end
end VertexMachine
