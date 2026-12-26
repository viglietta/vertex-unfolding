import VertexDecision.KitSpace

noncomputable section
namespace VertexDecision
open Flare Tilt Lock.Plate
open scoped Classical

def rational2 (x : V2) := ScalarQ x.1 ∧ ScalarQ x.2

def lens (u x : V2) := (dot2 u x,Plane.det u x)

namespace Lens
variable {u x y z : V2} {r b d : ℝ} {S : Set V2}

theorem exact_lens (a : rational2 u) (c : rational2 x) : rational2 (lens u x) :=
  ⟨(a.1.mul c.1).add (a.2.mul c.2),(a.1.mul c.2).sub (a.2.mul c.1)⟩

theorem distance (u x y : V2) : sq2 (lens u x - lens u y) = sq2 u * sq2 (x-y) := by
  simp [sq2,dot2,lens,Plane.det]
  ring

theorem turn (u x y z : V2) :
    Cell.turn (lens u x) (lens u y) (lens u z) = sq2 u * Cell.turn x y z := by
  simp [Cell.turn,sq2,dot2,lens,Plane.det]
  ring

theorem dual (u n x y : V2) :
    dot2 n (lens u x - lens u y) = dot2 (lens (u.1,-u.2) n) (x-y) := by
  simp [lens,dot2,Plane.det]
  ring

theorem width (a : ExceedsWidth S r) (h : 0 < r) (d : 0 < b)
    (small : b^2 ≤ sq2 u*r^2) : ExceedsWidth (lens u '' S) b := by
  intro n h₁
  let q := lens (u.1,-u.2) n
  have k : sq2 q = sq2 u := by
    have e := distance (u.1,-u.2) n 0
    rw [sub_zero,h₁,mul_one] at e
    simpa [q,lens,Plane.det,sq2,dot2] using e
  let t := Real.sqrt (sq2 u)
  have h₂ : 0 < sq2 u := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) small)
    (sq_nonneg r)
  have p : 0 < t := Real.sqrt_pos.mpr h₂
  have e : t^2 = sq2 u := Real.sq_sqrt h₂.le
  have ht : b ≤ t*r := by
    apply (sq_le_sq₀ d.le (by positivity : 0 ≤ t*r)).mp
    rwa [mul_pow,e]
  have a₁ : sq2 (t⁻¹ • q) = 1 := by
    change sq2 ((Real.sqrt (sq2 u))⁻¹ • q) = 1
    rw [← k]
    apply Compass.normalized
    intro v
    rw [v] at k
    simp [sq2,dot2] at k
    unfold sq2 dot2 at h₂
    linarith
  obtain ⟨x,hx,y,hy,j⟩ := a _ a₁
  refine ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,ht.trans_lt ?_⟩
  rw [dual,← lt_inv_mul_iff₀ p]
  simpa [q,dot2,mul_add,mul_assoc] using j

theorem projected (bound : sq2 u*d^2 < b^2) (size : sq2 (y-x) ≤ d^2)
    (pos : 0 < b) : |dot2 u x-dot2 u y| < b := by
  have h : (dot2 u x-dot2 u y)^2 + (Plane.det u y - Plane.det u x)^2 = sq2 u*sq2 (y-x) := by
    simp [sq2,dot2,Plane.det]
    ring
  have l := (mul_le_mul_of_nonneg_left size (Plane.sq_nonneg u)).trans_lt bound
  rw [← h] at l
  apply (sq_lt_sq₀ (abs_nonneg _) pos.le).mp
  rw [sq_abs]
  linarith [sq_nonneg (Plane.det u y-Plane.det u x)]

def point (x : V2) : P2 :=
  if h : rational2 x then (h.1.choose,h.2.choose) else 0

theorem convert (a : rational2 x) : real2 (point x) = x := by
  rw [point,dite_eq_left a]
  exact Prod.ext a.1.choose_spec a.2.choose_spec

def applyTo (u x : V2) := point (lens u x)

def Fits (xs : List V2) (s w : ℝ) (k : V2 → ℝ) (u : V2) :=
  rational2 u ∧ sq2 u = s ∧ 0 < s ∧
  (∃ r, 0 < r ∧ ExceedsWidth (Lock.Plate.corners xs) r ∧ w^2 ≤ s*r^2) ∧
  0 < w ∧ (∀ x ∈ Lock.Plate.corners xs, ∀ y ∈ Lock.Plate.corners xs,
    StrictSide (Lock.Plate.corners xs) x y → |dot2 u x-dot2 u y| < min (k x) (k y))

variable {xs : List V2} {s w : ℝ} {k : V2 → ℝ}

theorem Fits.fit (h : Fits xs s w k u) (exactPts : ∀ x ∈ Lock.Plate.corners xs, rational2 x) :
    PatternFit xs s w k (applyTo u) := by
  have eq (x : V2) (a : x ∈ Lock.Plate.corners xs) : real2 (applyTo u x) = lens u x :=
    convert (exact_lens h.1 (exactPts x a))
  obtain ⟨_,m,t,⟨r,p,l,j⟩,a,f⟩ := h
  refine ⟨?_,⟨a,?_⟩,?_,?_⟩
  · intro x hx y hy
    rw [eq x hx,eq y hy,distance,m]
  · rw [Set.image_congr (show Set.EqOn (real2 ∘ applyTo u) (lens u) (Lock.Plate.corners xs)
        from fun _ g => eq _ g)]
    exact width l p a (by rwa [m])
  · intro x hx y hy z hz g
    rw [eq x hx,eq y hy,eq z hz,turn,m]
    exact mul_pos t g
  · intro x hx y hy e
    rw [eq x hx,eq y hy]
    exact f _ hx _ hy e

end Lens
end VertexDecision
