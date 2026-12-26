import VertexDecision.UniversalRoofDesk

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

theorem sq_support {S : Set V2} {p : V2} {L : ℝ}
    (h : ∀ x ∈ S, sq2 (x-p) ≤ L^2) :
    ∀ x ∈ convexHull ℝ S, sq2 (x-p) ≤ L^2 := by
  have cv : Convex ℝ {x : V2 | sq2 (x-p) ≤ L^2} := by
    intro x hx y hy a b ha hb hab
    change sq2 (x-p) ≤ L^2 at hx
    change sq2 (y-p) ≤ L^2 at hy
    change sq2 (a • x + b • y - p) ≤ L^2
    have e : sq2 (a • x + b • y - p) =
        a*sq2 (x-p)+b*sq2 (y-p)-a*b*sq2 (x-y) := by
      rw [show b = 1-a by linarith only [hab]]
      simp only [sq2,dot2,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
        Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    rw [e]
    apply (sub_le_self _ (mul_nonneg (mul_nonneg ha hb) (Plane.sq_nonneg _))).trans
    exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul,hab,one_mul])
  exact fun _ e => convexHull_min (fun x hx => h x hx) cv e



def Launch.design {m : Core → FaceTriple} {f : Start U → V3 → V2} (a : c.Launch m f) : ShortBand.Profile.Roof.Design c.M c.allowance where
  region := c.ramp f
  endPt i := f (.inr i) (A.strip.pin A.sideLabel c.sel c.order c.p Parameters.tipIndex c.which (Cut,i))
  pair := a.support
  distinct := a.distinct
  small := by
    intro b x h
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    apply sq_support _ x hi
    rintro _ ⟨p,hp,rfl⟩
    exact a.size b i p hp

def ShortFiller.design {e : Wire} {g : V3 → V2} {k : FaceTriple}
    (a : c.ShortFiller e k g) : ShortBand.Profile.Roof.Design c.M c.allowance where
  region := polygon (Wall (Shell.filler e)) g
  endPt i := g (Peg (e,i))
  pair := a.support
  distinct := a.distinct
  small := by
    intro b
    apply sq_support
    rintro _ ⟨p,hp,rfl⟩
    exact a.size b p hp

end
end VertexDecision.Cap.Pins.StripCore

