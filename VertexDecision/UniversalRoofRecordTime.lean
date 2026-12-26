import VertexDecision.DiskChoiceRoster
import VertexDecision.UniversalRoofOutput
import VertexDecision.UniversalWideTimeTranscript
import VertexDecision.UniversalWideTimeStripSurface

noncomputable section
namespace VertexDecision.Universal.WideTime
open Flare DiskSection Cap Cap.Outline Cap.Pins FrameRecover Variants
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
set_option Elab.async false
variable {U K R : Type} [Fintype R] [Fintype U] [Fintype K] {A : Pins U K R}

open VertexDecision.Scan
attribute [local instance] Scan.diskDE Scan.edgeDE
attribute [local instance 2000] Scan.ordWalls Scan.ordDisks
open Cap.Patch

variable [DecidableEq R] [DecidableEq U] [DecidableEq K]
    (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K))
    {task : Prop} {n b : ℕ} {C M : R → Tilt.P2} {F : U → Tilt.P2} {w : U → ℝ}

theorem Roster.recorded (data : A.RawData task n C M F w)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b)
    (up : (A.solid M F 0 (A.point A.plates.start)).2.2 < (A.solid M F 0 (A.point A.root)).2.2)
    {m : ℕ} (plates : ∀ u, Flags.mass (A.plates.uses u) ≤ m)
    (privateStart : ∀ k, A.pin k ≠ A.plates.start)
    (yes : task → ∃ y t, A.Clean (Tilt.real2 ∘ C) y ∧ StripCore.South A y t) :
    let W := transcript A r k C M F n b
    Full W ∧ Tested (Binary.table (extension W)) m task := by
  obtain ⟨z,order,flex⟩ := prepareFlexible r k data capacity
  obtain ⟨metric,op⟩ := Roster.gate r k data capacity z up
  let l := coreVertices A (Scan.order k) (order_all k) r (Redrawn.Scan.marks A r k)
  have h := z.policy flex plates l.data l.all op metric privateStart data.extract yes
  dsimp only at h
  rw [order] at h
  obtain ⟨full,P,rep,valid,_,model⟩ := h
  exact ⟨full,tested (sameRepresentation _ rep) valid model⟩

end
end VertexDecision.Universal.WideTime

