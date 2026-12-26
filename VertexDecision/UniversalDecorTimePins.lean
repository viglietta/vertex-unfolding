import VertexDecision.UniversalDecorTimePlates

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

theorem exitT (h : Fast w fun x => (q x).input) (u : Fast w fun x => (s x).input)
    (l : Qval w L) (t : Fast w fun x => (q x).strutName (e x)) :
    ReadPoint w fun x => (s x).pin (L x) (.inl (e x)) := by
  apply bySum (i:=e) (c:=fun _ => VertexMachine.key) (d:=fun x => (q x).branchName)
    (f:=fun x p => xy ((s x).pin (L x) (.inl p))) t
  · intro B v j i g k
    exact left (pickT (Rows.via (oldEndsT u) j g) (i:=i) k)
  intro B v j i g k
  have a : Bit v (fun x => (i x).2.1) := left (right k)
  have m : Len v (fun x => (q (j x)).d) := (heightT h).via j g
  have n : Ix v (fun x => (i x).2.2) := right (right k)
  exact (Small.bit a)
    (fun r x => xy (Stock.attachment (L (j x)) r (q (j x)).d (i x).2.2.val))
    (fun r => pinT (l.via j g) m n r)

theorem entryT (h : Fast w fun x => (q x).input) (u : Fast w fun x => (s x).input)
    (L : A → ℚ) (t : Fast w fun x => (q x).strutName (e x)) :
    ReadPoint w fun x => (s x).pin (L x) (.inr (e x)) := by
  apply bySum (i:=e) (c:=fun _ => VertexMachine.key) (d:=fun x => (q x).branchName)
    (f:=fun x p => xy ((s x).pin (L x) (.inr p))) t
  · intro B v j i g k
    exact right (pickT (Rows.via (oldEndsT u) j g) (i:=i) k)
  intro B v j i g k
  have a : Bit v (fun x => (i x).2.1) := left (right k)
  have m : Len v (fun x => (q (j x)).d) := (heightT h).via j g
  have n : Ix v (fun x => (i x).2.2) := right (right k)
  have side := sideT (u.via j g) (z:=fun x => (i x).1) (left k) a
  refine ((eqNat n (m.add (Len.const 2))).branch side (Fast.const (xy (0,0)))).change
    fun x => ?_
  simp only [BaseData.pin,last,Fin.ext_iff,decide_eq_true_eq]
  split <;> rfl

theorem decorateT (h : Fast w fun x => (q x).input) (u : Fast w fun x => (s x).input)
    (l : Qval w L) : Fast w fun x => (s x).output (L x) := by
  apply Fast.pair (f:=fun x => encodeList ((List.finRange (Fintype.card (q x).Post)).map
    ((s x).faceEntry (L x)))) (g:=fun x => encodeList ((List.finRange (Fintype.card (q x).Strut)).map
    ((s x).edgeEntry (L x))))
  · apply Rows.transform (faceLinesT h)
    intro B v j i g k
    exact k.pair (plateT (h.via j g) (u.via j g) (l.via j g)
      (f:=fun x => (q (j x)).postIndex.symm (i x)) (right k))
  apply Rows.transform (edgeLinesT h)
  intro B v j i g k
  let r (x : B) := (q (j x)).strutIndex.symm (i x)
  have a : Fast v fun x => (q (j x)).strutName (r x) := left (right k)
  exact k.pair ((exitT (h.via j g) (u.via j g) (l.via j g) a).pair
    (entryT (h.via j g) (u.via j g) (L ∘ j) a))

end VertexDecision.Universal.Decor.Time
