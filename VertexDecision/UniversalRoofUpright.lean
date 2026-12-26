import VertexDecision.UniversalRoofLower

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

local notation "Floor" => A.strip.coreUses A.sideLabel c.sel c.order A.stripBase A.tile_count
local notation "Lines" => A.strip.coreEdge A.sideLabel c.sel c.order A.stripBase A.tile_count
local notation "Deck" => A.strip.deck A.sideLabel c.sel c.order (standard c.sel) A.tile_count A.stripBase
local notation "Label" => Option A.WallIndex
local notation "Rail" => fun w : Label => (Sum.inr (wallIndex A.sideLabel c.sel w) : Core)
local notation "Ground" => fun w : Label => (Sum.inr (A.stripBase.floor w) : CoreV (Low (R:=R)) A.WallIndex A.Bottom c.sel)
local notation "Sky" => fun w : Label => (Sum.inl (Patch.corner (A.strip.foot w)) : CoreV (Low (R:=R)) A.WallIndex A.Bottom c.sel)
local notation "Step" => A.strip.perm

theorem rise_bottom (dir : Direction Floor Lines) (up : c.rising dir none) (x : R) :
    dir.forward (.inl (A.owner x)) (.inr (A.point x)) (.inr (A.point (A.along x))) ∧
    Lines (.inr (A.point x)) (.inr (A.point (A.along x))) := by
  let w := A.plates.mark.symm (x,0)
  have a : A.stripBase.floor w = A.point x := by
    change A.plates.ground (A.plates.mark w) = _
    rw [show A.plates.mark w = _ from A.plates.mark.apply_symm_apply (x,0)]
    rfl
  have z : A.stripBase.floor (Step w) = A.point (A.along x) := by
    change A.plates.ground (A.plates.mark (A.strip.succ w)) = _
    rw [A.strip_order,A.plates.marked,show A.plates.mark w = _ from A.plates.mark.apply_symm_apply (x,0)]
    rfl
  have h : Walls.side Step A.stripBase.floor w := by
    unfold Walls.side
    rw [a,z]
    exact (A.plates.side_ne x).symm
  have r := c.edge_out h
  have u : Floor (.inl (A.owner x)) (Ground w) := by
    change A.plates.uses (A.owner x) (A.stripBase.floor w)
    rw [a]
    exact A.plates.seen _
  have v : Floor (.inl (A.owner x)) (Ground (Step w)) := by
    change A.plates.uses (A.owner x) (A.stripBase.floor (Step w))
    rw [z]
    exact A.plates.next_use _
  rw [← a,← z]
  obtain ⟨p,q,t,_⟩ := c.lower w
  refine ⟨?_,r⟩
  have i := dir.through (by simp) (c.edge_up w) r p t q
  have j := dir.opposite (by simp) r p q u v
  exact of_not_not (fun n => i.mp ((c.rising_all dir w).mp up) (j.mpr n))

theorem directed_floor {b : Batch Disk} {g : Disk → Fin 3} (dir : Direction (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) (A.strip.shortEdge A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g))
    (up : c.rising (c.restrictCore b g dir) none) (W : Disk → V3) (x : R) :
    dir.Matches (shortened c.sel c.p b g W) (.inl (.inl (A.owner x))) ⟨c.p (.inr (A.point x)),
      c.p (.inr (A.point (A.along x))),c.p (.inr (A.point (A.along (A.along x))))⟩ := by
  obtain ⟨f,l⟩ := c.rise_bottom _ up x
  refine ⟨.inl (.inr (A.point x)),.inl (.inr (A.point (A.along x))),
    .inl (.inr (A.point (A.along (A.along x)))),.inl ⟨_,_,l,rfl,rfl⟩,?_,?_,?_,?_,?_,f,rfl,rfl,rfl⟩
  · exact A.plates.seen x
  · exact A.plates.next_use x
  · exact ⟨A.along (A.along x),(A.stays _).trans (A.stays _),rfl⟩
  · exact fun e => A.long x (A.plates.unique _ _ ((A.stays _).trans (A.stays _)) (Sum.inr.inj (Sum.inl.inj e)))
  · exact fun e => A.plates.side_ne (A.along x) (Sum.inr.inj (Sum.inl.inj e))

def wallMark (i : Bool) : FaceTriple :=
  let w := host A.sideLabel i A.sideLabel
  ⟨c.p (.inr (A.stripBase.floor w)),c.p (.inl (Patch.corner (A.strip.foot w))),
   c.p (.inl (Patch.corner (A.strip.foot (A.strip.succ w))))⟩

theorem directed_wall {b : Batch Disk} {g : Disk → Fin 3} (dir : Direction (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) (A.strip.shortEdge A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g))
    (up : c.rising (c.restrictCore b g dir) none) (W : Disk → V3) (i : Bool) :
    dir.Matches (shortened c.sel c.p b g W) (.inl (coreStart Cut (.inr i))) (c.wallMark i) := by
  let w := host A.sideLabel i A.sideLabel
  have index : Rail w = coreStart Cut (.inr i) := by
    cases i <;> simp [w,wallIndex,exchange,coreStart,splitEdge,host,Shell.firstWall,Shell.filler]
  rw [← index]
  obtain ⟨l,_,q,k⟩ := c.lower w
  refine ⟨.inl (Ground w),.inl (Sky w),.inl (Sky (Step w)),.inl ⟨_,_,c.edge_up w,rfl,rfl⟩,l,q,k,
    by simp,?_,(c.rising_all _ w).mp up,rfl,rfl,rfl⟩
  exact fun e => Walls.no_loop A.stripBase w (A.strip.ridge_inj c.sel
    (congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj e))))

end
end VertexDecision.Cap.Pins.StripCore

