import VertexDecision.StripBuildSchedule
import VertexDecision.OrientedCore
import VertexDecision.OrientedSphere

namespace VertexDecision.StripBuild
open Cap

set_option maxHeartbeats 1700000 in
run_cmd
  Lean.Elab.Command.liftCoreM <| build
    ((``Plates.special,``Plates.faceLabel) :: initial)
    [``Pins.stand_core,``Plates.normalize] `VertexDecision.StripSign

end VertexDecision.StripBuild

noncomputable section
namespace VertexDecision.Cap.Pins.StripCore
open Flare Outline DiskSection Branches
open scoped Classical
section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 280000

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    {c : A.StripCore} {b : Batch (UnitDisk A.WallIndex c.sel)}
    {height : UnitDisk A.WallIndex c.sel → ℝ}

local notation "At" => install c.sel c.p b
local notation "Wall" => A.strip.coreFace A.sideLabel c.sel c.order A.stripBase A.tile_count c.p

theorem fixedTips.orientation (h : c.fixedTips b height) :
    ∃ (D : Direction (c.uses b) (c.adj b)) (core : CoreF U A.WallIndex c.sel → FaceTriple)
        (rev : UnitDisk A.WallIndex c.sel → Index → Bool),
      (∀ x, D.forward (Shell.plate (A.owner x)) (.inr (A.point x)) (.inr (A.point (A.along x)))) ∧
      StripSign.Cap.Pins.CoreOrder A c.sel c.p core ∧
      (∀ f, (core f).nondegenerate (Wall f)) ∧
      (∀ f j, D.Matches At f (b.orders core rev f j)) ∧
      (∀ v : Development (b.faces Wall), DirectedFaces v core rev → ∀ f, D.Agrees At f (v.place f)) := by
  have valid := h.1
  have s := A.strip_generated A.sideLabel c.sel c.order b.sort (install_correct c.ready.core valid)
  rw [install_faces valid] at s
  obtain ⟨d⟩ := @Direction.exists_of_sphere _ _ _ _ _ _ _ _ s
  obtain ⟨D,t⟩ := StripSign.Cap.Plates.normalize (A:=A.plates) (L:=A.strip) (agree:=A.strip_order)
    (sel:=c.sel) (ord:=c.order) (chart:=b.sort) (count:=A.tile_count) d True
  have up := (t none).mpr trivial
  obtain ⟨core,ordered,fit,ok⟩ := StripSign.Cap.Pins.stand_core A c.sel c.order c.p b (sphereFintype s) D up
  obtain ⟨rev,m⟩ := matching_orders valid D core fit
  refine ⟨D,core,rev,?_,ordered,ok,m,fun v signs f =>
    (m f false).agrees (sphereFintype s) (v.rigid f) (signs f false)⟩
  intro x
  exact (StripSign.Cap.Plates.bottom_direction (A:=A.plates) (L:=A.strip) (agree:=A.strip_order)
    (sel:=c.sel) (ord:=c.order) (chart:=b.sort) (count:=A.tile_count) D x).1.mp up

end
end VertexDecision.Cap.Pins.StripCore
