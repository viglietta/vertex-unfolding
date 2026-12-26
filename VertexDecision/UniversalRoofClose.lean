import VertexDecision.UniversalRoofDance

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

theorem roof {b : Batch Disk} {g : Disk → Fin 3} {W : Disk → V3} (flex : c.Flexible) (valid : ShortBand.Global c.M c.q Wall (rimPos c.sel c.p) c.rank b g W)
    (sched : c.Scheduled c.allowance b) (seats : c.ShortSeats b g)
    (privateStart : ∀ k, A.pin k ≠ A.plates.start)
    (start : ∀ m : Core → FaceTriple, StripSign.Cap.Pins.CoreOrder A c.sel c.p m →
      ∃ f : Start U → V3 → V2, c.Launch m f) :
    JointLayout (shortened c.sel c.p b g W) (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) (A.strip.shortEdge A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) := by
  letI : JointPlan c := ⟨b.sort⟩
  have world := short_realized valid
  have inj : Function.Injective c.p := by
    intro x y eq
    exact Sum.inl.inj (world.distinct (a₁:=.inl x) (a₂:=.inl y) eq)
  obtain ⟨dir,m,order,ok,good⟩ := c.stand valid
  obtain ⟨f,h⟩ := start m order
  obtain ⟨a⟩ := c.furnish flex m f h (fun e _ => good _)
  obtain ⟨frame,faith⟩ := ShortBand.Profile.Roof.given_frame world dir
  obtain ⟨slots,assigned,make⟩ := (seats.ordered rfl).prepare faith world
  obtain ⟨s,P,D,h⟩ := c.land a valid sched assigned (c.chirality b g dir)
  obtain ⟨T,t⟩ := found A
  have iso := c.canvas_metric h valid
  have up := ShortBand.Profile.Roof.upward world faith iso (c.choreography h dir ok rfl)
  exact make _ _ iso up (c.assembled_exact h assigned inj t) (c.canvas_paths b slots s T)
    (c.all_rims h assigned inj privateStart)

end
end VertexDecision.Cap.Pins.StripCore

