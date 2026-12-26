import VertexDecision.UniversalWideSphere
import VertexDecision.UniversalYardWorks
import VertexDecision.UniversalRoom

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

local instance closedInhab (x : Word) : Nonempty (Fin (supply x).n) :=
  ⟨(Printer.reaches x).choose⟩

local instance closedInhabPlates (x : Word) : Nonempty (Plates x) :=
  ⟨.inl (Printer.reaches x).choose⟩

open VertexDecision.Array (Equation)

theorem allStations {m n : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {L : ℚ}
    (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L) :
    Works big (TileTime.stations h Q large big)
      (Yard.combine (Room.family h large big)) := by
  have ok : Room.Uses (Q:=Q) large big (Yard.combine (Room.family h large big)) :=
    Yard.combine_on (Room.family h large big)
  exact Yard.works (Yard.combine_agrees _) (Room.ports ok) (Room.internal ok)

theorem prototype (x : Word) :
    ∃ (P : (assembly x).pins.Ancestry) (C : (assembly x).Flag → P2) (w : Plates x → ℝ),
      (assembly x).Scaled (real2 ∘ C) ∧ Prototype P C w :=
  lift x (allStations _ _ _)

theorem integer (x : Word) :
    ∃ (S : Instance) (e : Plates x ↪ S.F), S.plated 12 ∧
      Fintype.card S.F + Fintype.card S.N + 6141 ≤
        211212 * ((supply x).n * (2 * (supply x).height + 7)) ∧
      S.preserves e ∧ (S.selection e ↔ ∃ f, (assembly x).Placed f) ∧
      (S.unfolds → ∃ v, (Binary.parse x).2.eval v) ∧
      (((∃ v, (Binary.parse x).2.eval v) → Initial S) →
        ∀ policy, OrdinaryPolicy.Models S policy (∃ v, (Binary.parse x).2.eval v)) := by
  obtain ⟨P,C,w,h,k⟩ := prototype x
  exact surface x (data x) (recipe x).bound (P:=P) (C:=C) (w:=w) h k

end VertexDecision.Universal.Fabric.Wide
