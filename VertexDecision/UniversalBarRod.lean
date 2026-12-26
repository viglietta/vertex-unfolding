import VertexDecision.UniversalBarRail

noncomputable section
namespace VertexDecision.Universal.Bar
open Flare Node
open Trace.Build (Motion)

variable {F : Type} {D : Board F} {M : F → Motion} {s : ℤ}

private theorem transfer {a b p q : V2} {r : ℝ} (hr : 0 < r)
    (e : sq2 p = r^2 * sq2 a) (f : sq2 q = r^2 * sq2 b)
    (g : sq2 (p-q) = r^2 * sq2 (a-b))
    (k : Plane.det a b ≠ 0) : Plane.det p q ≠ 0 := by
  have h : dot2 p q = r^2 * dot2 a b := by
    simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub] at e f g ⊢
    linear_combination (e+f-g)/2
  intro bad
  have t := Plane.gram p q
  rw [e,f,h,bad] at t
  have z : (r^2 * Plane.det a b)^2 = 0 := by
    linear_combination r^4 * (Plane.gram a b) - t
  exact (mul_ne_zero (pow_ne_zero 2 hr.ne') k) (sq_eq_zero_iff.mp z)

namespace Install
variable (w : Install D s)

theorem independent (M : F → Motion) (i : F) (o a b : XY)
    (nd : Plane.det (realPt a - realPt o) (realPt b - realPt o) ≠ 0) :
    Plane.det (w.view M i a - w.view M i o) (w.view M i b - w.view M i o) ≠ 0 := by
  refine transfer (inv_pos.mpr w.positive) (w.distance M i a o) (w.distance M i b o) ?_ nd
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,w.distance]

theorem parallelogram (M : F → Motion) (i : F) (o a b d : XY) (h : a+b=d+o) :
    w.view M i a + w.view M i b = w.view M i d + w.view M i o := by
  have eq : a = d+o-b := eq_sub_of_add_eq h
  rw [eq]
  apply Prod.ext <;>
    simp [view,chart,Motion.go,Lock.Plate.world,Lock.place,Motion.back,Lock.localAt,
      realPt,dot2] <;> ring

end Install

theorem diagonal {A : Set V2} {a b d : V2} {t : ℝ}
    (o : (0:V2) ∈ A) (i : a ∈ A) (j : b ∈ A) (e : d ∈ A)
    (eq : a+b=d) (nd : Plane.det a b ≠ 0) (lo : 0 < t) (hi : t < 1) :
    t • d ∈ interior (convexHull ℝ A) := by
  subst d
  have c := convex_convexHull ℝ A
  have l := c (subset_convexHull ℝ A i) (subset_convexHull ℝ A e)
    (sub_nonneg.mpr hi.le) lo.le (by ring)
  have r := c (subset_convexHull ℝ A j) (subset_convexHull ℝ A e)
    (sub_nonneg.mpr hi.le) lo.le (by ring)
  apply OpenTriangle.mem_interior c (subset_convexHull ℝ A o) l r
  · convert mul_ne_zero (show 1-t^2 ≠ 0 by nlinarith) nd using 1
    simp [Plane.det]; ring
  have pos : 0 < 1+t := by linarith
  refine ⟨t/(1+t),t/(1+t),by positivity,by positivity,?_,?_⟩
  · rw [← add_div,div_lt_iff₀ pos]; linarith
  apply Prod.ext <;> simp <;> field_simp <;> ring

structure Mark (s : ℤ) (k : ℝ) where
  origin : XY
  tip : XY
  left : XY
  right : XY
  opposite : left+right = tip+origin
  thick : Plane.det (realPt left-realPt origin) (realPt right-realPt origin) ≠ 0
  length : sq2 (realPt tip-realPt origin) = (units s)^2 * (10000+k^2)

def scale (b : ℤ) := 2000000000000*b
def shift (b a : ℤ) : ℝ := a/(10000000*(b:ℝ))

def rhombus (a b : ℤ) (hb : 0 < b) : Mark (scale b) (shift b a) where
  origin := 0
  tip := (2000000000000*a,2000000000000*1000000000*b)
  left := (1000000000000*a-2000000000*b,1000000000000*1000000000*b+2*a)
  right := (1000000000000*a+2000000000*b,1000000000000*1000000000*b-2*a)
  opposite := by apply Prod.ext <;> simp <;> ring
  thick := by
    have p : 0 < (b:ℝ) := by exact_mod_cast hb
    apply ne_of_lt
    simp [Plane.det,realPt]
    nlinarith [sq_nonneg (a:ℝ),sq_pos_of_pos p]
  length := by
    have p : 0 < (b:ℝ) := by exact_mod_cast hb
    simp [sq2,dot2,units,scale,realPt,shift]
    field_simp
    ring

variable {k : ℝ} {w : Install D s} {r : Mark s k} {j : F}

structure Fixed (w : Install D s) (r : Mark s k) (j : F) : Prop where
  fresh : ∀ i, j ≠ w.node i
  origin : r.origin ∈ D.corners j
  tip : r.tip ∈ D.corners j
  left : r.left ∈ D.corners j
  right : r.right ∈ D.corners j
  pivot : ⟨w.node (arm true 17),j,w.offset (arm true 17),r.origin⟩ ∈ D.pins

namespace Fixed

theorem base (f : Fixed w r j) (h : D.rigid M) : w.view M j r.origin = 0 := by
  have pin := h.1.1 _ f.pivot
  change (M (w.node (arm true 17))).go (realPt (w.offset (arm true 17))) =
    (M j).go (realPt r.origin) at pin
  have a := w.atPoint h (arm true 17) (0,0)
  have e (q : XY) : point s q (0,0) = q := by simp [point]
  rw [e,Install.view,pin] at a
  norm_num [localPoint] at a
  exact a

theorem length (f : Fixed w r j) (h : D.rigid M) :
    sq2 (w.view M j r.tip) = 10000+k^2 := by
  have d := w.distance M j r.tip r.origin
  rw [f.base h,sub_zero,r.length,← mul_assoc,← mul_pow,inv_mul_cancel₀ w.positive.ne',
    one_pow,one_mul] at d
  exact d

theorem through (f : Fixed w r j) (h : D.rigid M) {t : ℝ} (lo : 0 < t) (hi : t < 1) :
    t • w.view M j r.tip ∈ interior (convexHull ℝ (w.area M j)) := by
  have nd := w.independent M j r.origin r.left r.right r.thick
  have sum := w.parallelogram M j _ _ _ _ r.opposite
  have o := w.within M f.origin
  rw [f.base h] at o
  rw [f.base h,add_zero] at sum
  rw [f.base h,sub_zero,sub_zero] at nd
  exact diagonal o (w.within M f.left) (w.within M f.right) (w.within M f.tip) sum nd lo hi

theorem direction (f : Fixed w r j) (h : D.rigid M) (small : |k| ≤ 1/1000) :
    let d := w.view M j r.tip
    |d.1| < 1/10000 ∧ |d.2 - 100| < 1/10000 := by
  have eq := f.length h
  have b := sq_le_sq.mpr (small.trans (le_abs_self _))
  exact Socket.direction (by nlinarith) (by linarith)
    (fun _ lo hi u => (w.exclude h f.fresh (f.through h lo hi)).1 (Socket.lower_in_jaws u))
    (fun _ lo hi => (w.exclude h f.fresh (f.through h lo hi)).2)

end Fixed
end VertexDecision.Universal.Bar
