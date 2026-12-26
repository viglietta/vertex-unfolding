import VertexDecision.UniversalSpliceStencil

noncomputable section
namespace VertexDecision.Universal.Decor
open Flare Trace.Build Ten.World Tilt
open Lock.Plate (Perimeter)
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

open Cap.Pins FrameRecover Variants
open Printer
open Bloom.Search.Binary.Gen Complexity

abbrev Plates (x : Word) := Face (supply x).D (supply x).height

local instance inhabitedPlates (x : Word) : Nonempty (Plates x) :=
  ⟨.inl (Printer.reaches x).choose⟩

theorem total (x : Word) {r : Rims (select x)} (s : Seating r (printed x) (span x))
    (width : ∀ i, (r.rim i).length ≤ 10) :
    Fintype.card (stencil x s).Flag ≤ 10 * ((supply x).n * (2 * (supply x).height + 7)) := by
  rw [Fintype.card_sigma]
  have l (i : Plates x) : ((stencil x s).list i).length ≤ 10 :=
    sides (r.base (unique_slots x)) _ width i
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    (Lock.Plate.corner_bound _).trans (l i))).trans
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ (printed_size x)

theorem surface (x : Word) {r : Rims (select x)} (s : Seating r (printed x) (span x))
    (width : ∀ i, (r.rim i).length ≤ 10)
    {P : (stencil x s).pins.Ancestry} {C : (stencil x s).Flag → P2}
    {w : Plates x → ℝ}
    (fit : (stencil x s).Scaled (real2 ∘ C)) (proto : Prototype P C w) :
    ∃ (S : Instance) (e : Plates x ↪ S.F), S.plated 10 ∧
      Fintype.card S.F + Fintype.card S.N + 6141 ≤
        176010 * ((supply x).n * (2 * (supply x).height + 7)) ∧
      S.preserves e ∧ (S.selection e ↔ ∃ f, (stencil x s).Placed f) ∧
      (S.unfolds → ∃ v, (Binary.parse x).2.eval v) ∧
      (((∃ v, (Binary.parse x).2.eval v) → Initial S) →
        ∀ policy, OrdinaryPolicy.Models S policy (∃ v, (Binary.parse x).2.eval v)) := by
  have l : ∀ i, ((stencil x s).list i).length ≤ 10 :=
    sides (r.base (unique_slots x)) _ width
  obtain ⟨S,e,valid,count,keep,part,h⟩ := cover_kit _ fit proto l
  have neg (u : S.unfolds) : ∃ v, (Binary.parse x).2.eval v := by
    obtain ⟨f,p⟩ := h u
    exact read_stencil x s p
  refine ⟨S,e,valid,?_,keep,part,neg,?_⟩
  · rw [count]
    exact (Nat.mul_le_mul_left 17601 (total x s width)).trans (by rw [← Nat.mul_assoc])
  intro init policy
  refine ⟨OrdinaryPolicy.has_frame valid.1,?_⟩
  intro G f faith
  exact ⟨fun u => (init u).all valid.1 policy faith,fun ⟨z,a,_⟩ => neg ⟨z,a⟩⟩

end VertexDecision.Universal.Decor
