import Flare.Layout
import Mathlib.Algebra.Module.Prod
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FunProp

noncomputable section

namespace Flare

open Filter Topology

def stretch (t : ℝ) (u : V3) : V3 := (u.1, u.2.1, t * u.2.2)

namespace Stretch

def crossNonzero (u v : V3) : Prop :=
  u.1 * v.2.2 - u.2.2 * v.1 ≠ 0 ∨ u.2.1 * v.2.2 - u.2.2 * v.2.1 ≠ 0

theorem cross_of_support {u v : V3} (sign : u.2.2 * v.2.2 < 0) (a b : ℝ)
    (hu : 0 < a*u.1 + b*u.2.1) (hv : 0 < a*v.1 + b*v.2.1) : crossNonzero u v := by
  by_contra h
  unfold crossNonzero at h
  have ex := not_ne_iff.mp (not_or.mp h).1
  have ey := not_ne_iff.mp (not_or.mp h).2
  have eq : (a*u.1 + b*u.2.1) * v.2.2 = (a*v.1 + b*v.2.1) * u.2.2 := by
    linear_combination a * ex + b * ey
  have neg := mul_neg_of_pos_of_neg hu sign
  have pos := mul_nonneg hv.le (sq_nonneg u.2.2)
  linarith only [neg, pos, congrArg (fun z => z * u.2.2) eq]

def angular (u v : V3) : Prop :=
  dot3 u v < 0 ∧ 49 * (sq3 u * sq3 v) < 64 * dot3 u v ^ 2

private theorem dot_cont {u v : ℝ → V3} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun r => dot3 (u r) (v r)) := by
  unfold dot3
  fun_prop

private theorem sq_cont {u : ℝ → V3} (hu : Continuous u) :
    Continuous (fun r => sq3 (u r)) := dot_cont hu hu

private theorem angular_cont {u v : ℝ → V3} (hu : Continuous u) (hv : Continuous v)
    (h : angular (u 0) (v 0)) :
    ∀ᶠ r : ℝ in 𝓝 0, angular (u r) (v r) := by
  have neg := (dot_cont hu hv).continuousAt.eventually_lt continuousAt_const h.1
  have angle := (continuous_const.mul ((sq_cont hu).mul (sq_cont hv))).continuousAt.eventually_lt
    (continuous_const.mul ((dot_cont hu hv).pow 2)).continuousAt h.2
  exact neg.and angle

private theorem dot_scale (t : ℝ) (u v : V3) :
    dot3 (t • u) (t • v) = t^2 * dot3 u v := by
  simp only [dot3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem sq_scale (t : ℝ) (u : V3) :
    sq3 (t • u) = t^2 * sq3 u := dot_scale _ _ _

theorem angular_scale {t : ℝ} (ht : 0 < t) {u v : V3} (h : angular u v) :
    angular (t • u) (t • v) := by
  unfold angular
  rw [dot_scale, sq_scale, sq_scale]
  refine ⟨mul_neg_of_pos_of_neg (sq_pos_of_pos ht) h.1, ?_⟩
  linarith only [mul_lt_mul_of_pos_left h.2 (show 0 < t^4 by positivity)]

private def flat (s : ℝ) (u : V3) : V3 := (s*u.1, s*u.2.1, u.2.2)

private theorem flat_cont (u : V3) : Continuous (fun s => flat s u) := by
  unfold flat
  fun_prop

private theorem undo {t : ℝ} (ht : 0 < t) (u : V3) :
    t • flat t⁻¹ u = stretch t u := by
  simp only [flat, stretch, Prod.smul_mk, smul_eq_mul, mul_inv_cancel_left₀ ht.ne']

theorem steep {u v : V3} (sign : u.2.2 * v.2.2 < 0) :
    ∀ᶠ t : ℝ in atTop, angular (stretch t u) (stretch t v) := by
  have initial : angular (flat 0 u) (flat 0 v) := by
    simp only [angular, sq3, dot3, flat, zero_mul, zero_add]
    exact ⟨sign, by linarith only [sq_pos_of_ne_zero sign.ne]⟩
  have small := angular_cont (flat_cont u) (flat_cont v) initial
  refine ((eventually_gt_atTop (0:ℝ)).and (tendsto_inv_atTop_zero.eventually small)).mono ?_
  rintro t ⟨ht, h⟩
  rw [← undo ht u, ← undo ht v]
  exact angular_scale ht h

private theorem gram (u v : V3) :
    sq3 u * sq3 v - dot3 u v ^ 2 =
      (u.1 * v.2.1 - u.2.1 * v.1)^2 + (u.1 * v.2.2 - u.2.2 * v.1)^2 +
      (u.2.1 * v.2.2 - u.2.2 * v.2.1)^2 := by
  unfold sq3 dot3
  ring

theorem independent {t : ℝ} (ht : 0 < t) {u v : V3} (h : crossNonzero u v) :
    0 < sq3 (stretch t u) * sq3 (stretch t v) - dot3 (stretch t u) (stretch t v)^2 := by
  rw [gram]
  simp only [stretch]
  rw [show u.1 * (t * v.2.2) - t * u.2.2 * v.1 =
      t * (u.1 * v.2.2 - u.2.2 * v.1) by ring,
    show u.2.1 * (t * v.2.2) - t * u.2.2 * v.2.1 =
      t * (u.2.1 * v.2.2 - u.2.2 * v.2.1) by ring]
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero ht.ne' h)))
      (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (sq_pos_of_ne_zero (mul_ne_zero ht.ne' h))


private def full (B : ℝ) (u v : V3) : Prop :=
  angular u v ∧ (100 * B)^2 * sq3 (v - u) < sq3 u * sq3 v - dot3 u v ^ 2

private theorem full_scale {B t : ℝ} (ht : 0 < t) {u v : V3} (h : full B u v) :
    full (t * B) (t • u) (t • v) := by
  refine ⟨angular_scale ht h.1, ?_⟩
  rw [← smul_sub, sq_scale, sq_scale, sq_scale, dot_scale]
  linarith only [mul_lt_mul_of_pos_left h.2 (show 0 < t^4 by positivity)]

private theorem full_cont (B : ℝ) {u v : ℝ → V3} (hu : Continuous u) (hv : Continuous v)
    (h : angular (u 0) (v 0)) (pos : 0 < sq3 (u 0) * sq3 (v 0) - dot3 (u 0) (v 0)^2) :
    ∀ᶠ s : ℝ in 𝓝 0, full (s * B) (u s) (v s) := by
  have left : Continuous fun s => (100 * (s * B))^2 * sq3 (v s - u s) :=
    ((continuous_const.mul (continuous_id'.mul continuous_const)).pow 2).mul
      (sq_cont (hv.sub hu))
  have right : Continuous fun s => sq3 (u s) * sq3 (v s) - dot3 (u s) (v s)^2 :=
    ((sq_cont hu).mul (sq_cont hv)).sub ((dot_cont hu hv).pow 2)
  exact (angular_cont hu hv h).and (left.continuousAt.eventually_lt right.continuousAt
    (show (100 * ((0 : ℝ) * B))^2 * sq3 (v 0 - u 0) <
        sq3 (u 0) * sq3 (v 0) - dot3 (u 0) (v 0)^2 by simpa using pos))

private theorem grow (B : ℝ) (a b : V3) {u v : V3} (h : angular u v)
    (pos : 0 < sq3 u * sq3 v - dot3 u v ^ 2) :
    ∀ᶠ L : ℝ in atTop, full B (a + L • u) (b + L • v) := by
  have small := full_cont B
    (show Continuous (fun s : ℝ => s • a + u) by fun_prop)
    (show Continuous (fun s : ℝ => s • b + v) by fun_prop)
    (by simpa using h) (by simpa using pos)
  refine ((eventually_gt_atTop (0:ℝ)).and (tendsto_inv_atTop_zero.eventually small)).mono ?_
  rintro L ⟨hL,h⟩
  simpa only [smul_add, smul_smul, mul_inv_cancel₀ hL.ne', one_smul,
    mul_inv_cancel_left₀ hL.ne'] using full_scale hL h

private theorem difference (p a u : V3) (t L k : ℝ) :
    stretch t (a + (L + k) • u) - stretch t p =
    stretch t (a + k • u - p) + L • stretch t u := by
  simp only [stretch, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_sub, Prod.snd_sub, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.smul_mk, Prod.mk.injEq]
  constructor
  · ring
  · constructor <;> ring

theorem spread {t : ℝ} (ht : 0 < t) {u v : V3}
    (angle : angular (stretch t u) (stretch t v)) (rank : crossNonzero u v)
    (B : ℝ) (p a b : V3) (α β : ℝ) :
    ∀ᶠ L : ℝ in atTop, Wide3 B (stretch t p)
      (stretch t (a + (L + α) • u)) (stretch t (b + (L + β) • v)) := by
  refine (grow B (stretch t (a + α • u - p)) (stretch t (b + β • v - p))
    angle (independent ht rank)).mono ?_
  intro L hl
  unfold Wide3
  dsimp only
  rw [difference, difference]
  exact ⟨hl.1.1, hl.1.2, hl.2⟩

end Stretch


theorem stretch_wide {ι : Type*} [Finite ι] (p a b u v : ι → V3) (α β : ι → ℝ)
    (sign : ∀ i, (u i).2.2 * (v i).2.2 < 0)
    (rank : ∀ i, Stretch.crossNonzero (u i) (v i)) :
    ∀ᶠ t : ℝ in atTop, ∀ B : ℝ, ∀ᶠ L : ℝ in atTop, ∀ i,
      Wide3 B (stretch t (p i)) (stretch t (a i + (L + α i) • u i))
        (stretch t (b i + (L + β i) • v i)) := by
  have steep : ∀ᶠ t : ℝ in atTop, ∀ i, Stretch.angular (stretch t (u i)) (stretch t (v i)) :=
    eventually_all.mpr (fun i => Stretch.steep (sign i))
  refine ((eventually_gt_atTop (0:ℝ)).and steep).mono ?_
  rintro t ⟨ht, angle⟩ B
  exact eventually_all.mpr (fun i => Stretch.spread ht (angle i) (rank i) B
    (p i) (a i) (b i) (α i) (β i))

end Flare

