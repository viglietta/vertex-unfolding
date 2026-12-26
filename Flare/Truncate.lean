import Flare.Stack
import Flare.Rational

noncomputable section
namespace Flare.Stack
open Filter Topology

variable {n : ℕ}

theorem dot_mix (a p q : V3) (w : ℝ) :
    dot3 a ((1-w) • p + w • q) = (1-w)*dot3 a p + w*dot3 a q := by
  simp only [dot3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

def axis (v : Vertex n) : V3 := (dot3 (view v) (point v))⁻¹ • view v

theorem axis_flat (v : Vertex n) : (axis v).2.2 = 0 := by
  simp [axis, view]

theorem axis_eval (v : Vertex n) (p : V3) :
    dot3 (axis v) p = dot3 (view v) p / dot3 (view v) (point v) := by
  simp only [axis, dot3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_eq_mul_inv]
  ring

theorem axis_exact (v : Vertex n) : dot3 (axis v) (point v) = 1 := by
  rw [axis_eval, div_self (view_pos v).ne']

theorem axis_lt {v w : Vertex n} (h : v ≠ w) : dot3 (axis v) (point w) < 1 := by
  rw [axis_eval, div_lt_one (view_pos v)]
  exact exposed h

structure Cut (n : ℕ) where
  gap : ℝ
  rat : ScalarQ gap
  pos : 0 < gap
  small : gap < 1
  off : ∀ v w : Vertex n, v ≠ w → 3 * gap < 1 - dot3 (axis v) (point w)

theorem cut_exists (n : ℕ) : Nonempty (Cut n) := by
  have off : ∀ᶠ t : ℝ in atTop, ∀ v w : Vertex n, v ≠ w →
      3 * t⁻¹ < 1 - dot3 (axis v) (point w) := by
    refine eventually_all.mpr fun v => eventually_all.mpr fun w => ?_
    by_cases h : v = w
    · exact Eventually.of_forall fun _ ne => (ne h).elim
    have e := (tendsto_inv_atTop_zero (𝕜 := ℝ)).eventually
      (gt_mem_nhds (show 0 < (1 - dot3 (axis v) (point w))/3 by linarith [axis_lt h]))
    exact e.mono fun t ht _ => by linarith
  obtain ⟨t, hq, ht, he⟩ := rational_eventually ((eventually_gt_atTop (1:ℝ)).and off)
  exact ⟨⟨t⁻¹, hq.inv, inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ ht, he⟩⟩

def shear (t : ℝ) (x : V3) : V3 := (x.1,x.2.1,x.2.2 + t*x.1 + t^2*x.2.1)
def dual (t : ℝ) (x : V3) : V3 := (x.1 - t*x.2.2, x.2.1 - t^2*x.2.2,x.2.2)
theorem shear_eval (t : ℝ) (x y : V3) : dot3 (dual t x) (shear t y) = dot3 x y := by
  dsimp [shear, dual, dot3]
  ring
theorem shear_axis (t : ℝ) (v : Vertex n) (y : V3) :
    dot3 (axis v) (shear t y) = dot3 (axis v) y := by
  simp [dot3, shear, axis_flat]

private theorem eventually_nonzero (f : ℝ → ℝ) (hf : Continuous f) (h : f 0 ≠ 0) :
    ∀ᶠ t : ℝ in atTop, f t⁻¹ ≠ 0 := by
  have a : Tendsto (fun t : ℝ => f t⁻¹) atTop (𝓝 (f 0)) :=
    hf.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  exact a.eventually (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds h)

theorem separate_heights (x y : V3) (h : x ≠ y) :
    ∀ᶠ t : ℝ in atTop, (shear t⁻¹ x).2.2 ≠ (shear t⁻¹ y).2.2 := by
  by_cases hz : x.2.2 = y.2.2
  · by_cases hx : x.1 = y.1
    · have hy : x.2.1 ≠ y.2.1 := fun he => h (Prod.ext hx (Prod.ext he hz))
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      simp [shear, hz, hx, hy, ht.ne']
    · filter_upwards [eventually_gt_atTop (0:ℝ), eventually_nonzero
        (fun r => x.1 - y.1 + r*(x.2.1-y.2.1)) (by fun_prop) (by simpa using sub_ne_zero.mpr hx)]
        with t ht he
      have ha := mul_ne_zero (inv_ne_zero ht.ne') he
      intro eq
      dsimp [shear] at eq
      apply ha
      linear_combination eq - hz
  · have a := eventually_nonzero (fun r => (shear r x).2.2 - (shear r y).2.2)
      (by dsimp [shear]; fun_prop) (by simpa [shear] using sub_ne_zero.mpr hz)
    exact a.mono fun _ he => sub_ne_zero.mp he

theorem vertical (f : Facet n) : (normal f).2.2 ≠ 0 := by
  rcases f with (b|⟨j,s⟩)
  · cases b <;> simp [normal,sg]
  · simp only [normal]
    split <;> dsimp
    · positivity
    · linarith [level_le j]

namespace Cut
variable (c : Cut n)

def weight (v : Vertex n) (i : Fin 3) :=
  c.gap / (1 - dot3 (axis v) (point (neighbor v i)))

theorem weights (v : Vertex n) (i : Fin 3) : 0 < c.weight v i ∧ c.weight v i < 1/3 := by
  have gap := c.off v (neighbor v i) (neighbor_ne v i).symm
  have h := c.pos
  have hp : 0 < 1 - dot3 (axis v) (point (neighbor v i)) := by linarith
  exact ⟨div_pos h hp, (div_lt_iff₀ hp).mpr (by linarith)⟩

def site (v : Vertex n) (i : Fin 3) :=
  (1-c.weight v i) • point v + c.weight v i • point (neighbor v i)

theorem clip (v : Vertex n) (i : Fin 3) : dot3 (axis v) (c.site v i) = 1 - c.gap := by
  rw [site,dot_mix,axis_exact]
  have e : c.weight v i * (1 - dot3 (axis v) (point (neighbor v i))) = c.gap :=
    div_mul_cancel₀ _ (sub_pos.mpr (axis_lt (neighbor_ne v i).symm)).ne'
  linarith

theorem below {v w : Vertex n} (h : w ≠ v) (i : Fin 3) :
    dot3 (axis w) (c.site v i) < 1 - c.gap := by
  rw [site, dot_mix]
  obtain ⟨a,b⟩ := c.weights v i
  have bound : dot3 (axis w) (point (neighbor v i)) ≤ 1 := by
    by_cases he : w = neighbor v i
    · rw [he,axis_exact]
    exact (axis_lt he).le
  have m := mul_lt_mul_of_pos_left (c.off w v h) (show 0 < 1-c.weight v i by linarith)
  have l := mul_lt_mul_of_pos_right b c.pos
  linarith only [m,l,mul_le_mul_of_nonneg_left bound a.le,c.pos]

theorem support_site (f : Facet n) (v : Vertex n) (i : Fin 3) :
    dot3 (normal f) (c.site v i) ≤ offset f ∧
      (dot3 (normal f) (c.site v i) = offset f ↔ Inc f v ∧ Inc f (neighbor v i)) := by
  rw [site,dot_mix]
  obtain ⟨a,b⟩ := c.weights v i
  have d : 0 < 1 - c.weight v i := by linarith
  have j := mul_le_mul_of_nonneg_left (support f v) d.le
  have k := mul_le_mul_of_nonneg_left (support f (neighbor v i)) a.le
  refine ⟨by linarith, ?_, ?_⟩
  · intro eq
    constructor
    · by_contra h
      linarith [mul_lt_mul_of_pos_left (strict h) d]
    · by_contra h
      linarith [mul_lt_mul_of_pos_left (strict h) a]
  · rintro ⟨h,h'⟩
    rw [(tight _ _).mpr h,(tight _ _).mpr h']
    ring

theorem on_neighbor (v : Vertex n) (i j : Fin 3) :
    dot3 (normal (facet v j)) (c.site v i) = offset (facet v j) ↔ j ≠ i := by
  rw [(c.support_site _ _ _).2, inc_neighbor, and_iff_right (facet_mem _ _)]

theorem distinct (v : Vertex n) : Function.Injective (c.site v) := by
  intro i j eq
  by_contra h
  have r := (c.on_neighbor v j i).mpr h
  rw [← eq] at r
  exact (c.on_neighbor v i i).mp r rfl

theorem general_position :
    ∃ t : ℝ, ScalarQ t ∧ ∀ v : Vertex n, Function.Injective
      (fun i => (shear t (c.site v i)).2.2) := by
  have h : ∀ᶠ t : ℝ in atTop, ∀ v : Vertex n, ∀ i j : Fin 3, i ≠ j →
      (shear t⁻¹ (c.site v i)).2.2 ≠ (shear t⁻¹ (c.site v j)).2.2 := by
    refine eventually_all.mpr fun v => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : i = j
    · exact Eventually.of_forall fun _ ne => (ne he).elim
    exact (separate_heights _ _ ((c.distinct v).ne he)).mono fun _ ht _ => ht
  obtain ⟨t,hq,ht⟩ := rational_eventually h
  exact ⟨t⁻¹,hq.inv,fun v i j e => by_contra fun h' => ht v i j h' e⟩

end Cut
end Flare.Stack

namespace Flare.Stack
variable {n : ℕ}

theorem sgQ (s : Bool) : ScalarQ (sg s) := by
  unfold sg
  split
  · exact ScalarQ.one
  · exact ScalarQ.one.neg

theorem baseQ (k : Level n) : ScalarQ (N n) ∧ ScalarQ (K n) ∧ ScalarQ (k.val : ℝ) := by
  have h : ScalarQ (N n) := (ScalarQ.nat n).add ScalarQ.one
  exact ⟨h,(h.add ScalarQ.three).pow 2,ScalarQ.nat _⟩

theorem pointQ (v : Vertex n) : PointQ (point v) := by
  obtain ⟨a,b,c⟩ := baseQ v.1
  have x : ScalarQ (X v.1) := by
    apply ((b.sub (ScalarQ.two.mul c)).sub (c.pow 2)).sub
    split
    · exact ScalarQ.one
    · exact ScalarQ.zero
  have y : ScalarQ (Y v.1) := by
    apply ((b.sub (ScalarQ.two.mul (a.sub c))).sub ((a.sub c).pow 2)).sub
    split
    · exact ScalarQ.zero
    · exact ScalarQ.one
  exact ⟨(sgQ _).mul x, (sgQ _).mul y, c⟩

theorem axisQ (v : Vertex n) : PointQ (axis v) := by
  obtain ⟨a,_,c⟩ := baseQ v.1
  have h : PointQ (view v) :=
    ⟨((a.sub c).add ScalarQ.one).mul (sgQ _),
     (c.add ScalarQ.one).mul (sgQ _),ScalarQ.zero⟩
  exact PointQ.smul (h.dot (pointQ v)).inv h

theorem Cut.siteQ (c : Cut n) (v : Vertex n) (i : Fin 3) : PointQ (c.site v i) := by
  have h : ScalarQ (c.weight v i) :=
    c.rat.div (ScalarQ.one.sub ((axisQ v).dot (pointQ (neighbor v i))))
  exact (PointQ.smul (ScalarQ.one.sub h) (pointQ v)).add (PointQ.smul h (pointQ _))

theorem shearQ {t : ℝ} {x : V3} (ht : ScalarQ t) (hx : PointQ x) : PointQ (shear t x) :=
  ⟨hx.1,hx.2.1,(hx.2.2.add (ht.mul hx.1)).add ((ht.pow 2).mul hx.2.1)⟩

end Flare.Stack
