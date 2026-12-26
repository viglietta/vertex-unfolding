import VertexDecision.UniversalRoofRim
import VertexDecision.OrientedBelt
import VertexDecision.StripBuildOrder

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

def restrictCore (b : Batch Disk) (g : Disk → Fin 3) (dir : Direction (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) (A.strip.shortEdge A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g)) :
    Direction Floor Lines where
  forward i x y := dir.forward (.inl i) (.inl x) (.inl y)
  reverse a x y := dir.reverse (.inl ⟨_,_,a,rfl,rfl⟩) x y
  opposite n a x y z t := dir.opposite (Sum.inl_injective.ne n) (.inl ⟨_,_,a,rfl,rfl⟩) x y z t
  through n a e x y z := dir.through (Sum.inl_injective.ne n) (.inl ⟨_,_,a,rfl,rfl⟩)
    (.inl ⟨_,_,e,rfl,rfl⟩) x y z

def rising (dir : Direction Floor Lines) (w : Label) := dir.forward (Rail w) (Ground w) (Sky w)

theorem lower (w : Label) :
    Floor (Rail w) (Ground w) ∧ Floor (Rail w) (Ground (Step w)) ∧
    Floor (Rail w) (Sky w) ∧ Floor (Rail w) (Sky (Step w)) :=
  Walls.lower_inc Deck A.stripBase (shellEquiv A.sideLabel c.sel) w

theorem edge_up (w : Label) : Lines (Ground w) (Sky w) := Walls.upright Deck A.stripBase w

theorem edge_out {w : Label} (h : Walls.side Step A.stripBase.floor w) : Lines (Ground w) (Ground (Step w)) :=
  Walls.across Deck A.stripBase h

theorem rising_step (dir : Direction Floor Lines) (w : Label) :
    c.rising dir w ↔ c.rising dir (Step w) := by
  obtain ⟨a,b,r,d⟩ := c.lower w
  obtain ⟨a',_,r',_⟩ := c.lower (Step w)
  have ne : Rail w ≠ Rail (Step w) := by
    intro e
    have z := (shellEquiv (U:=U) A.sideLabel c.sel).injective
      (a₁:=.inr (.inr w)) (a₂:=.inr (.inr (Step w))) (congrArg Sum.inl e)
    exact Walls.no_loop A.stripBase w (Sum.inr.inj (Sum.inr.inj z)).symm
  have h := dir.opposite ne (c.edge_up (Step w)) b d a' r'
  by_cases t : Ground w = Ground (Step w)
  · have k := c.edge_up w
    rw [t] at k
    have n : Sky w ≠ Sky (Step w) := fun j =>
      Walls.no_loop A.stripBase w (A.strip.ridge_inj c.sel (congrArg Sum.inl (Sum.inl.inj j))).symm
    have i := dir.through n k (c.edge_up (Step w)) b r d
    change dir.forward _ (Ground w) _ ↔ dir.forward _ _ _
    rw [t,i,h,not_not]
  have y := c.edge_out (w:=w) (fun e => t (congrArg Sum.inr e))
  have i := dir.through (by simp) (c.edge_up w) y a r b
  have j := dir.reverse y a b
  have back : Lines (Ground (Step w)) (Ground w) := Walls.both Deck A.stripBase (original c.sel (Ground w)) (original c.sel (Ground (Step w))) y
  have k := dir.through (by simp) back (c.edge_up (Step w)) b a d
  unfold rising
  rw [i,j,k,h,not_not,not_not]

theorem rising_all (dir : Direction Floor Lines) (v : Label) :
    c.rising dir none ↔ c.rising dir v := by
  induction A.strip.cycle none v with
  | refl => exact Iff.rfl
  | @tail a b _ t ih =>
    subst b
    exact ih.trans (c.rising_step dir _)

end
end VertexDecision.Cap.Pins.StripCore

