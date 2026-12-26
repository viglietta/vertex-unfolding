import VertexDecision.UniversalRoofClose
import VertexDecision.UniversalRamp

noncomputable section
namespace VertexDecision.Cap.Pins.StripCore
open Flare Outline DiskSection Branches Cap.Links
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 750000
set_option Elab.async false
set_option maxRecDepth 4096

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    (c : A.StripCore)
local notation "Disk" => UnitDisk A.WallIndex c.sel
local notation "Wire" => SurfaceE A.WallIndex c.sel
local notation "Cut" => splitEdge A.sideLabel c.sel
local notation "Wall" => A.strip.coreFace A.sideLabel c.sel c.order A.stripBase A.tile_count c.p
local notation "Peg" => A.strip.pin A.sideLabel c.sel c.order c.p Parameters.tipIndex c.which
local notation "Core" => CoreF U A.WallIndex c.sel
local notation "Graph" => A.strip.structureGraph A.sideLabel c.G c.sel c.order
local notation "Req" => A.strip.Requests A.sideLabel Parameters.tipIndex c.sel c.order c.which
local notation "Body" => A.FinalFaces c.sel
local notation "Face" => ShortF U A.WallIndex c.sel
local notation "Point" => ShortV (Low (R:=R)) A.WallIndex A.Bottom c.sel

open Variants FrameRecover

theorem roof_clean {b : Batch Disk} {g : Disk → Fin 3} {W : Disk → V3} (flex : c.Flexible) (valid : ShortBand.Global c.M c.q Wall (rimPos c.sel c.p) c.rank b g W)
    (sched : c.Scheduled c.allowance b) (seats : c.ShortSeats b g)
    (privateStart : ∀ k, A.pin k ≠ A.plates.start)
    {C y : R → V2} {t B : ℝ} (op : c.Opening B) (wide : margin A C ≤ B)
    (metric : A.congruent C (outlineFloor c.p)) (q : A.Clean C y) (s : South A y t) :
    JointLayout (shortened c.sel c.p b g W) (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) (A.strip.shortEdge A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) :=
  c.roof flex valid sched seats privateStart (op.launch wide metric q s)

theorem roof_rules {b : Batch Disk} {g : Disk → Fin 3} {W : Disk → V3} (flex : c.Flexible) (valid : ShortBand.Global c.M c.q Wall (rimPos c.sel c.p) c.rank b g W)
    (sched : c.Scheduled c.allowance b) (seats : c.ShortSeats b g)
    (privateStart : ∀ k, A.pin k ≠ A.plates.start)
    (tall : ∀ d, c.t ≤ b.t d) {C : R → V2} (metric : A.congruent C (outlineFloor c.p))
    {task : Prop} (read : A.Paper C → task)
    (write : task → ∀ m : Core → FaceTriple, StripSign.Cap.Pins.CoreOrder A c.sel c.p m →
      ∃ f : Start U → V3 → V2, c.Launch m f)
    {x : Point → ETR.Point} {r : ℝ}
    (sphere : PolyhedralSphere (FaceOn (ETR.spatial ∘ x) (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g)) (ETR.spatial ∘ x) (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) (A.strip.shortEdge A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g))
    (pos : 0 < r) (eq : ETR.spatial ∘ x = Dilation.mul r (shortened c.sel c.p b g W)) :
    (∃ (dir : Direction (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) (A.strip.shortEdge A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g)) (frame : Frame Face Point), Faithful dir frame) ∧
    ∀ (dir : Direction (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) (A.strip.shortEdge A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g)) frame, Faithful dir frame →
      ∀ policy, Unfolds policy frame (ETR.spatial ∘ x) (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) ↔ task := by
  exact ⟨OrdinaryPolicy.has_frame sphere,
    (one_layout sphere pos eq (yes:=task) (fun d h => read (short_read metric valid tall privateStart d h))).2
      (fun t => c.roof flex valid sched seats privateStart (write t))⟩

end
end VertexDecision.Cap.Pins.StripCore

