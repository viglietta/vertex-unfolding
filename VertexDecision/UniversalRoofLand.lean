import VertexDecision.UniversalRoofZones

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
    (c : A.StripCore) [plan : JointPlan c]
local notation "Disk" => UnitDisk A.WallIndex c.sel
local notation "Wire" => SurfaceE A.WallIndex c.sel
local notation "Cut" => splitEdge A.sideLabel c.sel
local notation "Wall" => A.strip.coreFace A.sideLabel c.sel c.order A.stripBase A.tile_count c.p
local notation "Peg" => c.shortPin plan.chart
local notation "Core" => CoreF U A.WallIndex c.sel
local notation "Graph" => A.strip.structureGraph A.sideLabel c.G c.sel c.order
local notation "Req" => A.strip.Requests A.sideLabel Parameters.tipIndex c.sel c.order c.which
local notation "Body" => A.FinalFaces c.sel
local notation "Face" => ShortF U A.WallIndex c.sel
local notation "Point" => ShortV (Low (R:=R)) A.WallIndex A.Bottom c.sel

def landing (slots : ∀ d, Req d → ShortBand.Index) (b : Batch Disk)
    (g : Disk → Fin 3) (W : Disk → V3)
    (mir : Disk → Bool) {m : Core → FaceTriple} (a : c.Cabinet m)
    (s : Seats Graph) (P : Wire → V2 → V2) (D : Disk → ShortBand.Panel → ShortBand.Pt → V2) :=
  ShortBand.Profile.Roof.Layout (s.dock (exact_tree _ _ _ _ c.ready.spans) Cut b)
    b g W (c.counter slots) mir (c.supply a) P D

theorem land {m : Core → FaceTriple} (a : c.Cabinet m)
    {b : Batch Disk} {g : Disk → Fin 3} {W : Disk → V3}
    (h : ShortBand.Global c.M c.q Wall (rimPos c.sel c.p) c.rank b g W)
    (sched : c.Scheduled c.allowance b)
    {slots : ∀ d, Req d → ShortBand.Index} (assigned : c.Assigned b g slots) (mir : Disk → Bool) :
    ∃ s P D, c.landing slots b g W mir a s P D := by
  have base := c.allowance_bounds.1
  have n : 0 < Fintype.card Body := Fintype.card_pos_iff.mpr ⟨.inl Shell.firstWall⟩
  obtain ⟨_,s,time,_⟩ := sched
  exact ⟨s,ShortBand.Profile.Roof.run h time (zero_lt_one.trans_le base) (Nat.succ_le_succ n)
    (c.counter slots) (c.counter_unique assigned) (c.counter_triangle assigned) mir (c.supply a)⟩

end
end VertexDecision.Cap.Pins.StripCore

