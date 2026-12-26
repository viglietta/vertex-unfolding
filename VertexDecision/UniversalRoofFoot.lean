import VertexDecision.UniversalRoofCross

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

def bottom (u : U) : Face := .inl (.inl u)

def wall (k : Bool) : Face := .inl (coreStart Cut (.inr k))

def floorPt (x : R) : Point := .inl (.inr (A.point x))

theorem marked (b : Batch Disk) (g : Disk → Fin 3) (x : R) :
    (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) (c.bottom (A.owner x)) (c.floorPt x) :=
  ⟨x,rfl,rfl⟩

theorem foot_used {m : Core → FaceTriple} (a : c.Cabinet m) (b : Batch Disk) (g : Disk → Fin 3)
    (inj : Function.Injective c.p) (j : Bool) :
    (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) (c.wall j) (c.floorPt (rootPin A j)) ∧
    (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) (c.bottom (A.owner A.root)) (c.floorPt (rootPin A j)) := by
  obtain ⟨u,v,-⟩ := a.chief.foot j
  have p : Wall (coreStart Cut (.inr j)) (c.p (.inr (A.point (rootPin A j)))) := by
    cases j <;> exact v
  obtain ⟨x,hx,eq⟩ := p
  have e := inj eq
  subst x
  obtain ⟨y,hy,r⟩ := u
  have e := inj r
  subst y
  exact ⟨hx,hy⟩

theorem arm_start (b : Batch Disk) (g : Disk → Fin 3) (k : K) :
    (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) (c.bottom (A.graph.left k)) (c.floorPt (A.pin (.inl k))) ∧
    (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) (c.bottom (A.graph.right k)) (c.floorPt (A.pin (.inl k))) := by
  exact ⟨⟨_,A.first k,rfl⟩,⟨_,A.second k,(A.joint k).symm⟩⟩

theorem occurrence {m : Core → FaceTriple} {a : c.Cabinet m}
    {b : Batch Disk} {g : Disk → Fin 3} {W : Disk → V3}
    {slots : ∀ d, Req d → ShortBand.Index} {mir : Disk → Bool}
    {s : Seats Graph} {P : Wire → V2 → V2} {D : Disk → ShortBand.Panel → ShortBand.Pt → V2}
    (h : c.landing slots b g W mir a s P D) (i : Start U) :
    c.shade b g (c.canvas a b g W P D) (.inl (coreStart Cut i)) =
      P Cut '' polygon (Branches.initial Wall Cut i) (a.printed (coreStart Cut i)) := by
  rw [c.wall_view h,c.whole]
  rcases i with u|(_|_) <;> rfl

theorem wall_meets {m : Core → FaceTriple} {a : c.Cabinet m}
    {b : Batch Disk} {g : Disk → Fin 3} {W : Disk → V3}
    {slots : ∀ d, Req d → ShortBand.Index} {mir : Disk → Bool}
    {s : Seats Graph} {P : Wire → V2 → V2} {D : Disk → ShortBand.Panel → ShortBand.Pt → V2}
    (h : c.landing slots b g W mir a s P D) (inj : Function.Injective c.p) (j : Bool) :
    c.Touch b g (c.canvas a b g W P D) (c.bottom (A.owner A.root)) (c.wall j) := by
  obtain ⟨u,v,eq,k⟩ := a.chief.foot j
  obtain ⟨l,r⟩ := c.foot_used a b g inj j
  refine ⟨_,⟨r,l,?_⟩,?_⟩
  · rw [wall,canvas,c.whole]
    exact congrArg (P Cut) eq
  change c.shade _ _ _ (.inl (coreStart Cut (.inl (A.owner A.root)))) ∩
      c.shade _ _ _ (.inl (coreStart Cut (.inr j))) = _
  rw [c.occurrence h,c.occurrence h,← Set.image_inter (h.rotations Cut).2.2.2,k,Set.image_singleton]
  rfl

theorem joined {m : Core → FaceTriple} {a : c.Cabinet m}
    {b : Batch Disk} {g : Disk → Fin 3} {W : Disk → V3}
    {slots : ∀ d, Req d → ShortBand.Index} {mir : Disk → Bool}
    {s : Seats Graph} {P : Wire → V2 → V2} {D : Disk → ShortBand.Panel → ShortBand.Pt → V2}
    (h : c.landing slots b g W mir a s P D) (j : K) :
    c.Touch b g (c.canvas a b g W P D) (c.bottom (A.graph.left j)) (c.bottom (A.graph.right j)) := by
  obtain ⟨eq,k⟩ := a.chief.original j
  obtain ⟨l,r⟩ := c.arm_start b g j
  refine ⟨_,⟨l,r,congrArg (P Cut) eq⟩,?_⟩
  change c.shade _ _ _ (.inl (coreStart Cut (.inl (A.graph.left j)))) ∩
      c.shade _ _ _ (.inl (coreStart Cut (.inl (A.graph.right j)))) = _
  rw [c.occurrence h,c.occurrence h,← Set.image_inter (h.rotations Cut).2.2.2,k,Set.image_singleton]
  rfl

end
end VertexDecision.Cap.Pins.StripCore

