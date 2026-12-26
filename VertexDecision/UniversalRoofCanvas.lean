import VertexDecision.DiskShortRoofFloor
import VertexDecision.UniversalRoofLand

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

def sideRead (b : Batch Disk) (d : Disk) : Point → ShortBand.Pt :=
  Function.invFun (Outline.shortPoint c.sel b.sort d)

theorem side_read (b : Batch Disk) (d : Disk) (j : ShortBand.Pt) :
    c.sideRead b d (Outline.shortPoint c.sel b.sort d j) = j :=
  Function.leftInverse_invFun (fun _ _ h => (shortPoint_inj c.sel b.sort h).2) j

def canvas {m : Core → FaceTriple} (a : c.Cabinet m) (b : Batch Disk)
    (g : Disk → Fin 3) (W : Disk → V3) (P : Wire → V2 → V2)
    (D : Disk → ShortBand.Panel → ShortBand.Pt → V2) : Face → Point → V2
  | .inl i => P (c.sectionOf i) ∘ a.printed i ∘ shortened c.sel c.p b g W
  | .inr (d,i) => D d i ∘ c.sideRead b d

theorem at_disk {m : Core → FaceTriple} (a : c.Cabinet m) (b : Batch Disk)
    (g : Disk → Fin 3) (W : Disk → V3) (P : Wire → V2 → V2)
    (D : Disk → ShortBand.Panel → ShortBand.Pt → V2) (d : Disk) (i : ShortBand.Panel) (j : ShortBand.Pt) :
    c.canvas a b g W P D (.inr (d,i)) (Outline.shortPoint c.sel b.sort d j) = D d i j := by
  simp [canvas,side_read]

def shade (b : Batch Disk) (g : Disk → Fin 3) (z : Face → Point → V2) (f : Face) :=
  convexHull ℝ (StrictTree.corners (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) z f)

theorem wall_view {m : Core → FaceTriple} {a : c.Cabinet m}
    {b : Batch Disk} {g : Disk → Fin 3} {W : Disk → V3}
    {slots : ∀ d, Req d → ShortBand.Index} {mir : Disk → Bool}
    {s : Seats Graph} {P : Wire → V2 → V2} {D : Disk → ShortBand.Panel → ShortBand.Pt → V2}
    (h : c.landing slots b g W mir a s P D) (i : Core) :
    c.shade b g (c.canvas a b g W P D) (.inl i) = P (c.sectionOf i) '' polygon (Wall i) (a.printed i) := by
  rw [shade,polygon,← (h.rotations _).2.2.1]
  apply congrArg (convexHull ℝ)
  ext y
  constructor
  · rintro ⟨v|v,hv,rfl⟩
    · exact ⟨_,⟨_,⟨v,hv,rfl⟩,rfl⟩,rfl⟩
    contradiction
  rintro ⟨_,⟨_,⟨v,hv,rfl⟩,rfl⟩,rfl⟩
  exact ⟨.inl v,hv,rfl⟩

theorem plate_view {m : Core → FaceTriple} (a : c.Cabinet m) (b : Batch Disk)
    (g : Disk → Fin 3) (W : Disk → V3) (P : Wire → V2 → V2)
    (D : Disk → ShortBand.Panel → ShortBand.Pt → V2) (d : Disk) (i : ShortBand.Panel) :
    c.shade b g (c.canvas a b g W P D) (.inr (d,i)) = ShortBand.Profile.Roof.shape (ShortBand.profile b g d) (D d) i := by
  apply congrArg (convexHull ℝ)
  ext y
  constructor
  · rintro ⟨_,⟨j,hj,rfl⟩,rfl⟩
    exact ⟨j,hj,(c.at_disk a b g W P D d i j).symm⟩
  rintro ⟨j,hj,rfl⟩
  exact ⟨_,⟨j,hj,rfl⟩,c.at_disk a b g W P D d i j⟩

theorem canvas_metric {m : Core → FaceTriple} {a : c.Cabinet m}
    {b : Batch Disk} {g : Disk → Fin 3} {W : Disk → V3}
    {slots : ∀ d, Req d → ShortBand.Index} {mir : Disk → Bool}
    {s : Seats Graph} {P : Wire → V2 → V2} {D : Disk → ShortBand.Panel → ShortBand.Pt → V2}
    (h : c.landing slots b g W mir a s P D)
    (valid : ShortBand.Global c.M c.q Wall (rimPos c.sel c.p) c.rank b g W) :
    StrictTree.Metric (shortened c.sel c.p b g W) (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) (c.canvas a b g W P D) := by
  rintro (i|⟨d,i⟩) x y hx hy
  · have atWall (v : Point) (p : (A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g) (.inl i) v) : Wall i ((shortened c.sel c.p b g W) v) := by
      cases v
      · exact ⟨_,p,rfl⟩
      contradiction
    rw [canvas,Function.comp_apply,Function.comp_apply,Function.comp_apply,Function.comp_apply,
      (h.rotations _).1]
    exact (c.printed a i).1 _ _ (atWall _ hx) (atWall _ hy)
  obtain ⟨v,p,rfl⟩ := hx
  obtain ⟨w,r,rfl⟩ := hy
  rw [at_disk,at_disk,short_local valid,short_local valid]
  exact h.metric d i v w p r

end
end VertexDecision.Cap.Pins.StripCore

