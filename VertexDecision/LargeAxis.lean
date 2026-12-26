import VertexDecision.TilePegs
import VertexDecision.StationPegs
import VertexDecision.StationTip
import VertexDecision.LinkAxis
import VertexDecision.StationEdge

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate
open scoped Classical

variable {s : ℝ} {d : Descriptor} {u : V2} {f : Front}

def Descriptor.fits (d : Descriptor) (s : ℝ) (u : V2) :=
  Lens.Fits (d.outlineAt s) (d.factor s) (d.widthAt s) (d.budget s) u

theorem narrow_sides (h : Tiny s) (ok : d.admissible) (g : d.large = true)
    {x : V2} (m : specialAt d s x) : Tight s (d.cornerSet s) x := by
  rcases m with ⟨w,z,r,rfl⟩|⟨p,rfl⟩
  · cases d with
    | tile a b c e => exact tile_pegs h a b c e w z r
    | station o f => exact station_pegs (o := o) (f := f) h ok w z r
    | _ => contradiction
  · cases d with
    | station o f => exact (station_crown (f := f) h o ok p).1
    | _ => contradiction

theorem large_fits (h : Tiny s) (ok : d.admissible) (g : d.large = true)
    (q : rational2 u) (w : sq2 u = (2/5)^2)
    (span : ∀ x ∈ d.cornerSet s, ∀ y ∈ d.cornerSet s, StrictSide (d.cornerSet s) x y →
      |dot2 u x-dot2 u y| < 6/5) : d.fits s u := by
  have scale : d.factor s = (2/5)^2 := by cases d <;> first | rfl | contradiction
  unfold Descriptor.fits Lens.Fits
  rw [scale,boosted _ _ g]
  refine ⟨q,w,by norm_num,?_,by norm_num,?_⟩
  · cases d with
    | tile a b c e => exact ⟨_,by norm_num,ordinary_width h.sm a b c e,by norm_num⟩
    | station o f => exact ⟨_,by norm_num,station_width h.1 h.sm o (f := f) ok,by norm_num⟩
    | _ => contradiction
  intro x a y b t
  have pay (z : V2) (e : x = z ∨ y = z) : |dot2 u x-dot2 u y| < d.budget s z := by
    rw [Descriptor.budget,ite_eq_left g]
    split
    next m =>
      have r := (narrow_sides h ok g m).size (Descriptor.ring h ok).rich a b t e
      apply Lens.projected _ (le_of_lt r) (size_order h).1
      rw [w,narrow,delta]
      linarith [pow_pos h.1 4]
    next => exact span x a y b t
  exact lt_min (pay x (.inl rfl)) (pay y (.inr rfl))

theorem tile_fit {a b c d : Label} (h : Tiny s) (ok : Allowed a b c d)
    (q : rational2 u) (w : sq2 u = (2/5)^2) : (Descriptor.tile a b c d).fits s u := by
  apply large_fits (d := .tile a b c d) h ok rfl q w
  intro x e y f t
  have k := follow (Descriptor.ring (d := .tile a b c d) h ok) (tile_first s a b c d)
    (ordinary_short h.1 h.sm a b c d) e f t
  have j := mul_lt_mul_of_pos_left k (by norm_num : 0 < ((2:ℝ)/5)^2)
  have z : (dot2 u x-dot2 u y)^2 + (Plane.det u y-Plane.det u x)^2 = sq2 u*sq2 (y-x) := by
    simp [sq2,dot2,Plane.det]; ring
  rw [w] at z
  apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 6/5)).mp
  rw [sq_abs]
  linarith [sq_nonneg (Plane.det u y-Plane.det u x)]

def upward : V2 := (0,2/5)

theorem station_fit (h : Tiny s) (o : Bool) (ok : f.admissible) :
    (Descriptor.station o f).fits s upward := by
  apply large_fits (d := .station o f) h ok rfl (by unfold upward; scalar_closure) (by norm_num [upward,sq2,dot2])
  intro x e y b t
  have k := follow (Descriptor.ring (d := .station o f) h ok) rfl
    (station_projected h.1 h.sm o ok (show f.orientation true by cases f <;> first | trivial | rfl))
    e b t N (by norm_num [N,sq2,dot2]) (by norm_num [N,coord])
  norm_num [upward,N,dot2,abs_lt] at k ⊢
  constructor <;> linarith

end VertexDecision.Trace.Build
