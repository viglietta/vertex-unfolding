import VertexDecision.UniversalWideSpace

noncomputable section
namespace VertexDecision.Universal.Fabric.Wide
open Decor
open Flare Trace.Build Ten.World Tilt
open Lock.Plate (Perimeter)
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 260000
set_option maxRecDepth 4096

open Cap.Pins FrameRecover Variants
open Printer
open Bloom.Search.Binary.Gen Complexity


local instance inhabitedPlates (x : Word) : Nonempty (Plates x) :=
  ⟨.inl (Printer.reaches x).choose⟩

theorem size_bound (x : Word) {r : Rims (select x)} (s : Seating r (Decor.printed x) (Printer.span x))
    (width : ∀ i, (r.rim i).length ≤ 12) (i : Plates x) :
    ((stencil x s).list i).length ≤ 12 := by
  rcases i with v|z
  · exact width v
  exact (branches_short (r.base (unique_slots x)) (Printer.span x) z).2.trans (by decide)

theorem total (x : Word) {r : Rims (select x)} (s : Seating r (Decor.printed x) (Printer.span x))
    (width : ∀ i, (r.rim i).length ≤ 12) :
    Fintype.card (stencil x s).Flag ≤ 12 * ((supply x).n * (2 * (supply x).height + 7)) := by
  rw [Fintype.card_sigma]
  have l (i : Plates x) : ((stencil x s).list i).length ≤ 12 :=
    size_bound x s width i
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    (Lock.Plate.corner_bound _).trans (l i))).trans
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ (printed_size x)

theorem surface (x : Word) {r : Rims (select x)} (s : Seating r (Decor.printed x) (Printer.span x))
    (width : ∀ i, (r.rim i).length ≤ 12)
    {P : (stencil x s).pins.Ancestry} {C : (stencil x s).Flag → P2}
    {w : Plates x → ℝ}
    (fit : (stencil x s).Scaled (real2 ∘ C)) (proto : Prototype P C w) :
    ∃ (S : Instance) (e : Plates x ↪ S.F), S.plated 12 ∧
      Fintype.card S.F + Fintype.card S.N + 6141 ≤
        211212 * ((supply x).n * (2 * (supply x).height + 7)) ∧
      S.preserves e ∧ (S.selection e ↔ ∃ f, (stencil x s).Placed f) ∧
      (S.unfolds → ∃ v, (Binary.parse x).2.eval v) ∧
      (((∃ v, (Binary.parse x).2.eval v) → Initial S) →
        ∀ policy, OrdinaryPolicy.Models S policy (∃ v, (Binary.parse x).2.eval v)) := by
  have l : ∀ i, ((stencil x s).list i).length ≤ 12 :=
    size_bound x s width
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

structure Spec {F : Type} {D : Board F} (f : Weld D → Bool) (a : Sound D) (L : ℚ) where
  rims : Rims f
  set : Seating rims a L
  bound : ∀ j, (rims.rim j).length ≤ 12

def recipe (x : Word) : Spec (select x) (Decor.printed x) (Printer.span x) where
  rims := base (ample x) (TileTime.configured x) (sourceOrder x)
    (Decor.printed x) (Printer.tree x) (unique_slots x) (f:=select x) (selected x)
  set := seat (ample x) (TileTime.configured x) (sourceOrder x)
    (Decor.printed x) (Printer.tree x) (unique_slots x) (f:=select x) (selected x)
  bound := Wide.bound (ample x) (TileTime.configured x) (sourceOrder x)
    (Decor.printed x) (Printer.tree x) (unique_slots x) (f:=select x) (selected x) (TileTime.compatible TileTime.raw)

def data (x : Word) := (recipe x).set

def assembly (x : Word) := stencil x (data x)

theorem small (x : Word) (i : Plates x) :
    ((assembly x).list i).length ≤ 12 := size_bound x (data x) (recipe x).bound i

theorem sound (x : Word) {f} (ok : (assembly x).Placed f) :
    ∃ v, (Binary.parse x).2.eval v := read_stencil x (data x) ok

end VertexDecision.Universal.Fabric.Wide
