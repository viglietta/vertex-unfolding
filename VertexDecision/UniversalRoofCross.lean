import VertexDecision.UniversalRoofPair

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

def peg (v : End Wire) : Point :=
  .inl (socket c.sel ((Graph).port v) (c.shortLabel _ (c.desk v)))

theorem installed (b : Batch Disk) (g : Disk → Fin 3) {slots : ∀ d, Req d → ShortBand.Index}
    (a : c.Assigned b g slots) (v : End Wire) :
    c.peg v = Outline.shortPoint c.sel b.sort ((Graph).port v)
      (ShortBand.Profile.Roof.shoulder (ShortBand.profile b g ((Graph).port v)) (c.counter slots v)) := by
  unfold peg
  rw [← ((a _).2 (c.desk v)).1]
  rfl

theorem wall_seated {m : Core → FaceTriple} (a : c.Cabinet m) (v : End Wire) (b : Batch Disk) (g : Disk → Fin 3)
    (inj : Function.Injective c.p) :
    (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) (.inl (Seats.exterior Cut v)) (c.peg v) := by
  obtain ⟨x,used,eq⟩ := c.pin_used a v
  rw [c.desk_label] at eq
  have u := inj eq
  subst x
  exact used

theorem arm {m : Core → FaceTriple} {a : c.Cabinet m}
    {b : Batch Disk} {g : Disk → Fin 3} {W : Disk → V3}
    {slots : ∀ d, Req d → ShortBand.Index} {mir : Disk → Bool}
    {s : Seats Graph} {P : Wire → V2 → V2} {D : Disk → ShortBand.Panel → ShortBand.Pt → V2}
    (h : c.landing slots b g W mir a s P D) (assigned : c.Assigned b g slots) (inj : Function.Injective c.p)
    (v : End Wire) :
    StrictTree.Link (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) (c.canvas a b g W P D) (.inl (Seats.exterior Cut v))
      (.inr ((Graph).port v,ShortBand.side (c.counter slots v))) (c.peg v) := by
  refine ⟨c.wall_seated a v b g inj,?_,?_⟩
  · rw [c.installed b g assigned]
    exact ⟨ShortBand.Profile.Roof.shoulder (ShortBand.profile b g ((Graph).port v)) (c.counter slots v),
      ⟨rfl,.inl rfl⟩,rfl⟩
  rw [c.installed b g assigned v,at_disk]
  have q := h.joints v
  rw [c.supply_pin a] at q
  rw [canvas,Function.comp_apply,Function.comp_apply,c.extLabel,← c.installed b g assigned v]
  change P v.1 (a.printed _ (c.p (socket c.sel ((Graph).port v) _))) = _
  rw [← c.desk_label v]
  exact q

theorem arm_only {m : Core → FaceTriple} {a : c.Cabinet m}
    {b : Batch Disk} {g : Disk → Fin 3} {W : Disk → V3}
    {slots : ∀ d, Req d → ShortBand.Index} {mir : Disk → Bool}
    {s : Seats Graph} {P : Wire → V2 → V2} {D : Disk → ShortBand.Panel → ShortBand.Pt → V2}
    (h : c.landing slots b g W mir a s P D) {i : Core} {d : Disk} {f : ShortBand.Panel} {x : V2}
    (left : x ∈ c.shade b g (c.canvas a b g W P D) (.inl i))
    (right : x ∈ c.shade b g (c.canvas a b g W P D) (.inr (d,f))) :
    ∃ v : End Wire, i = Seats.exterior Cut v ∧ d = (Graph).port v ∧
      f = ShortBand.side (c.counter slots v) ∧ x = (c.canvas a b g W P D) (.inl i) (c.peg v) := by
  rw [c.wall_view h] at left
  rw [c.plate_view] at right
  obtain ⟨y,hy,rfl⟩ := left
  obtain ⟨k,l,n,r⟩ := h.hits (c.sectionOf i) d f _
    ⟨y,c.supply_zone a i hy,rfl⟩ right
  have e := (h.rotations _).2.2.2 r
  have e' : i = Seats.exterior Cut (c.sectionOf i,k) :=
    c.pin_private a _ i rfl (e ▸ hy)
  refine ⟨(c.sectionOf i,k),e',l,n,?_⟩
  have t := c.supply_pin a (c.sectionOf i,k)
  rw [c.desk_label,← e'] at t
  exact r.trans (congrArg (P (c.sectionOf i)) t)

theorem cross_ok {m : Core → FaceTriple} {a : c.Cabinet m}
    {b : Batch Disk} {g : Disk → Fin 3} {W : Disk → V3}
    {slots : ∀ d, Req d → ShortBand.Index} {mir : Disk → Bool}
    {s : Seats Graph} {P : Wire → V2 → V2} {D : Disk → ShortBand.Panel → ShortBand.Pt → V2}
    (h : c.landing slots b g W mir a s P D) (assigned : c.Assigned b g slots) (inj : Function.Injective c.p)
    (T : StrictTree.Tree U) (i : Core) (d : Disk) (f : ShortBand.Panel) :
    c.Correct b g (c.canvas a b g W P D) (ShortBand.Profile.Roof.tree (s.dock (exact_tree _ _ _ _ c.ready.spans) Cut b) (c.counter slots) T) (.inl i) (.inr (d,f)) := by
  rw [Correct,ShortBand.Profile.Roof.cross_adj]
  constructor
  · rintro ⟨v,rfl,rfl,rfl⟩
    have k := c.arm h assigned inj v
    refine ⟨_,k,Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ?_)⟩
    · rintro x ⟨l,r⟩
      obtain ⟨w,a,p,_,e⟩ := c.arm_only h l r
      have eq := Seats.exterior_unique (exact_tree _ _ _ _ c.ready.spans) Cut p a
      subst w
      exact e
    exact ⟨subset_convexHull ℝ _ ⟨_,k.1,rfl⟩,subset_convexHull ℝ _ ⟨_,k.2.1,k.2.2.symm⟩⟩
  intro no
  refine Set.disjoint_left.mpr fun x l r => ?_
  obtain ⟨w,a,p,k,_⟩ := c.arm_only h l r
  exact no ⟨w,a,p,k⟩

end
end VertexDecision.Cap.Pins.StripCore

