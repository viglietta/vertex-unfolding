import VertexDecision.UniversalWideTree
import VertexDecision.UniversalWideOutput

noncomputable section
namespace VertexDecision.Universal.Fabric.Wide
open Decor
open Flare Trace.Build Ten.World Tilt
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
set_option Elab.async false

open Cap.Pins FrameRecover Variants Printer
open Bloom.Search.Binary.Gen Complexity

local instance inhab (x : Word) : Nonempty (Fin (supply x).n) :=
  ⟨(Printer.reaches x).choose⟩

local instance inhabPlates (x : Word) : Nonempty (Plates x) :=
  ⟨.inl (Printer.reaches x).choose⟩

theorem lift (x : Word) {g : Profiles (TileTime.configured x)}
    (ok : Works (ample x) (TileTime.configured x) g) :
    ∃ (P : (assembly x).pins.Ancestry) (C : (assembly x).Flag → P2) (w : Plates x → ℝ),
      (assembly x).Scaled (real2 ∘ C) ∧ Prototype P C w := by
  let _ : Nonempty (Fin (sourceOrder x).data.n) := ⟨(Printer.reaches x).choose⟩
  exact ready (ample x) (TileTime.configured x) g (sourceOrder x) (Decor.printed x)
    (Printer.tree x) (unique_slots x) (f:=select x) (selected x) (Printer.reaches x).choose
    (supply x).height ok

theorem sphere (x : Word) {g : Profiles (TileTime.configured x)}
    (ok : Works (ample x) (TileTime.configured x) g) :
    ∃ (S : Instance) (e : Plates x ↪ S.F), S.plated 12 ∧
      Fintype.card S.F + Fintype.card S.N + 6141 ≤
        211212 * ((supply x).n * (2 * (supply x).height + 7)) ∧
      S.preserves e ∧ (S.selection e ↔ ∃ f, (assembly x).Placed f) ∧
      (S.unfolds → ∃ v, (Binary.parse x).2.eval v) ∧
      (((∃ v, (Binary.parse x).2.eval v) → Initial S) →
        ∀ policy, OrdinaryPolicy.Models S policy (∃ v, (Binary.parse x).2.eval v)) := by
  obtain ⟨P,C,w,h,k⟩ := lift x ok
  exact surface x (data x) (recipe x).bound (P:=P) (C:=C) (w:=w) h k

end VertexDecision.Universal.Fabric.Wide
