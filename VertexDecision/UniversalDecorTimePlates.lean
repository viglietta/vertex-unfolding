import VertexDecision.UniversalDecorTimeBase

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.Decor.Time
open Cap
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A B : Type} {w : A → Word} {v : B → Word}
  {q : A → Job} {m : A → ℕ}
  {p : ∀ x, Key (q x).a.D} {z : ∀ x, Weld (q x).a.D}
  {b : ∀ x, Branch (q x).a.D (q x).d}
  {e : ∀ x, (q x).Strut} {f : ∀ x, (q x).Post}

open Tilt
variable {s : ∀ x, BaseData (q x)} {L : A → ℚ}

theorem pickT {i : ∀ x, Fin (m x)} {c : ∀ x, Fin (m x) → Word}
    (a : Rows w (fun x => List.finRange (m x)) c) (t : Ix w i) :
    Fast w fun x => c x (i x) := by
  refine (Rows.pick a (fun x => Fin.cast List.length_finRange.symm (i x)) t).change fun x => ?_
  simp only [List.get_finRange,Fin.cast_cast,Fin.cast_refl,id_eq]

theorem rimsT (u : Fast w fun x => (s x).input) :
    Rows w (fun x => List.finRange (q x).a.n)
      (fun x i => UniversalRun.outline ((s x).rim i)) := left u

theorem oldEndsT (u : Fast w fun x => (s x).input) :
    Rows w (fun x => List.finRange (q x).a.D.pins.length) (fun x => BaseData.heads (s x).main) :=
  left (right u)

theorem sideEndsT (u : Fast w fun x => (s x).input) :
    Rows w (fun x => List.finRange (q x).a.D.welds.length) (fun x => BaseData.heads (s x).side) :=
  right (right u)

theorem sideT (u : Fast w fun x => (s x).input) (t : Ix w z) {j : A → Bool}
    (c : Bit w j) : ReadPoint w fun x => (s x).side (z x) (j x) := by
  have a := pickT (sideEndsT u) t
  refine (c.branch (left a) (right a)).change fun x => ?_
  dsimp only
  cases j x <;> rfl

theorem plateT (h : Fast w fun x => (q x).input) (u : Fast w fun x => (s x).input)
    (l : Qval w L) (t : Fast w fun x => (q x).postName (f x)) :
    Fast w fun x => UniversalRun.outline ((s x).plate (L x) (f x)) := by
  apply bySum (i:=f) (c:=fun _ => VertexMachine.key) (d:=fun x => (q x).branchName)
    (f:=fun x p => UniversalRun.outline ((s x).plate (L x) p)) t
  · intro B v j i g k
    exact pickT (Rows.via (rimsT u) j g) (i:=i) k
  intro B v j i g k
  have a : Bit v (fun x => (i x).2.1) := left (right k)
  have m := (heightT h).via j g
  have n : Ix v (fun x => (i x).2.2) := right (right k)
  exact (Small.bit a)
    (fun r x => UniversalRun.outline
      (Stock.polygon (L (j x)) r (q (j x)).d (i x).2.2.val).reverse)
    (fun r => reversed (s:=fun x => Stock.polygon (L (j x)) r (q (j x)).d (i x).2.2.val)
      (polygonT (l.via j g) m n r))

end VertexDecision.Universal.Decor.Time
