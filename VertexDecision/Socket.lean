import Flare.Plane

noncomputable section
namespace VertexDecision.Socket
open Flare

def upper (u : V2) : Prop :=
  |u.1| ≤ 1 / 4 ∧ -2 * |u.1| ≤ u.2 ∧ u.2 ≤ |u.1| / 2

def lower (u : V2) : Prop :=
  |u.1| ≤ 1 / 5 ∧ |u.2| ≤ 1 / 5 ∧ -2 * |u.1| ≤ u.2 ∧ u.2 ≤ 10000000 * |u.1|

def beam (u : V2) : Prop := u.2 = -8 ∧ |u.1| ≤ 4

def probe (a b : V2) : V2 := (9 / 20 : ℝ) • a + (1 / 20 : ℝ) • b

theorem probe_inside (p a b : V2) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    OpenTriangle p (p+a) (p+b) (p + t • probe a b) := by
  refine ⟨t * (9 / 20), t * (1 / 20), by positivity, by positivity, by linarith, ?_⟩
  apply Prod.ext <;> simp [probe] <;> ring

theorem probe_sq {a b : V2} (ha : sq2 a = 1/25) (hb : sq2 b = 1/25)
    (hab : dot2 a b = 0) : sq2 (probe a b) = 82/10000 := by
  simp [sq2, dot2, probe] at *
  linear_combination 81/400 * ha + 1/400 * hb + 18/400 * hab

theorem probe_dot {a b : V2} (ha : sq2 a = 1/25) (hb : sq2 b = 1/25)
    (hab : dot2 a b = 0) : dot2 (probe a b) (probe b a) = 18/10000 := by
  simp [sq2, dot2, probe] at *
  linear_combination 9/400 * ha + 9/400 * hb + 82/400 * hab

private theorem coord_bound {x y a : ℝ} (ha : 0 < a) (h : x*x + y*y < a*a) :
    |x| < a := by
  rw [abs_lt]
  constructor
  · by_contra! h'
    nlinarith [sq_nonneg (x+a), sq_nonneg y]
  · by_contra! h'
    nlinarith [sq_nonneg (x-a), sq_nonneg y]

private theorem probe_box {v : V2} (hv : sq2 v = 82/10000) :
    |v.1| < 91/1000 ∧ |v.2| < 91/1000 := by
  unfold sq2 dot2 at hv
  exact ⟨coord_bound (y := v.2) (by norm_num) (by linarith),
    coord_bound (y := v.1) (by norm_num) (by linarith)⟩

private theorem horizontal {q : V2} (hx : |q.1| ≤ 1/4) (hy : q.2 = 0) :
    upper q := by
  exact ⟨hx, by linarith [abs_nonneg q.1], by linarith [abs_nonneg q.1]⟩

theorem probe_below {p v : V2} (hx : |p.1| ≤ 1/1000) (hyn : |p.2| ≤ 1/1000)
    (hy : p.2 < 0) (hv : sq2 v = 82/10000)
    (apart : ∀ t : ℝ, 0 < t → t ≤ 1 → ¬ upper (p + t • v)) :
    |v.1| < 1/20 ∧ v.2 < -3/40 := by
  obtain ⟨h1,h2⟩ := probe_box hv
  have inside (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
      |(p + t • v).1| ≤ 1/4 := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_of_nonneg ht]
    nlinarith
  have below : p.2 + v.2 < 0 := by
    by_contra! h
    have pos : 0 < v.2 := by linarith
    let t := -p.2 / v.2
    have ht : 0 < t := div_pos (by linarith) pos
    have ht' : t ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
    apply apart t ht ht'
    apply horizontal (inside t ht.le ht')
    simp [t, div_mul_cancel₀ _ pos.ne']
  have avoid := apart 1 (by norm_num) le_rfl
  have near := inside 1 (by norm_num) le_rfl
  simp only [one_smul] at avoid near
  have bound : 2 * |p.1 + v.1| < -(p.2 + v.2) := by
    by_contra! h
    apply avoid
    refine ⟨near, ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add]
    · linarith
    · linarith [abs_nonneg (p.1 + v.1)]
  have small : |v.1| < 1/20 := by
    have t := abs_add_le (p.1 + v.1) (-p.1)
    rw [add_neg_cancel_comm, abs_neg] at t
    linarith [(abs_le.mp hyn).1, (abs_lt.mp h2).1]
  refine ⟨small, ?_⟩
  unfold sq2 dot2 at hv
  obtain ⟨lo,up⟩ := abs_lt.mp small
  by_contra! h
  have vu : v.2 < 1/1000 := by linarith [(abs_le.mp hyn).1]
  nlinarith [mul_nonneg (sub_nonneg.mpr up.le) (sub_nonneg.mpr lo.le),
    mul_nonneg (sub_nonneg.mpr vu.le) (sub_nonneg.mpr h)]

theorem probe_zero {p v : V2} (hx : |p.1| ≤ 1/1000) (hy : p.2 = 0)
    (hv : sq2 v = 82/10000)
    (apart : ∀ t : ℝ, 0 < t → t ≤ 1 → ¬ upper (p + t • v)) : p = 0 := by
  obtain ⟨h1,h2⟩ := probe_box hv
  by_cases hz : p.1 = 0
  · exact Prod.ext hz hy
  have hp := abs_pos.mpr hz
  have h := abs_sub_abs_le_abs_sub (p.1 + |p.1| * v.1) p.1
  rw [add_sub_cancel_left, abs_mul, abs_abs] at h
  have t := abs_sub_abs_le_abs_sub p.1 (p.1 + |p.1| * v.1)
  rw [abs_sub_comm, add_sub_cancel_left, abs_mul, abs_abs] at t
  apply False.elim
  apply apart |p.1| hp (by linarith)
  unfold upper
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hy, zero_add]
  obtain ⟨lo,up⟩ := abs_lt.mp h2
  have a := mul_lt_mul_of_pos_left h1 hp
  have b := mul_lt_mul_of_pos_left lo hp
  have c := mul_lt_mul_of_pos_left up hp
  exact ⟨by linarith, by linarith, by linarith⟩

theorem pinned {p l a b : V2}
    (hx : |p.1| ≤ 1/1000) (hy : |p.2| ≤ 1/1000)
    (lx : |l.1| ≤ 1/4) (ly : l.2 < 0)
    (ha : sq2 a = 1/25) (hb : sq2 b = 1/25) (hab : dot2 a b = 0)
    (diag : ∀ t : ℝ, 0 < t → t < 1 → ¬ upper (p + t • (l - p)))
    (pend : ∀ q, OpenTriangle p (p+a) (p+b) q → ¬ upper q) :
    p = 0 := by
  have left (t : ℝ) (ht : 0 < t) (htu : t ≤ 1) : ¬ upper (p + t • probe a b) :=
    pend _ (probe_inside _ _ _ ht htu)
  have right (t : ℝ) (ht : 0 < t) (htu : t ≤ 1) : ¬ upper (p + t • probe b a) := by
    have h := probe_inside p b a ht htu
    obtain ⟨x,y,px,py,s,e⟩ := h
    apply pend
    exact ⟨y,x,py,px,by linarith, by rw [e]; simp only [add_assoc, add_comm _ (x • _)]⟩
  have hs := probe_sq ha hb hab
  have hs' := probe_sq hb ha (by unfold dot2 at *; linarith)
  rcases lt_trichotomy p.2 0 with h|h|h
  · obtain ⟨ax,ay⟩ := probe_below hx hy h hs left
    obtain ⟨bx,by'⟩ := probe_below hx hy h hs' right
    have d := probe_dot ha hb hab
    unfold dot2 at d
    have xx := mul_le_mul_of_nonneg_left bx.le (abs_nonneg (probe a b).1)
    rw [← abs_mul] at xx
    have prod := mul_pos (sub_pos.mpr ay) (sub_pos.mpr by')
    linarith [(abs_le.mp xx).1]
  · exact probe_zero hx h hs left
  · have den : 0 < p.2 - l.2 := by linarith
    let t := p.2 / (p.2 - l.2)
    have ht : 0 < t := div_pos h den
    have hu : t < 1 := (div_lt_iff₀ den).mpr (by linarith)
    apply False.elim
    apply diag t ht hu
    apply horizontal
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      rw [show p.1 + t * (l.1 - p.1) = (1-t)*p.1 + t*l.1 by ring]
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul,abs_mul,abs_of_pos ht,abs_of_pos (sub_pos.mpr hu)]
      nlinarith [mul_le_mul_of_nonneg_left hx (sub_pos.mpr hu).le]
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, t]
      rw [show l.2 - p.2 = -(p.2 - l.2) by ring, mul_neg, div_mul_cancel₀ _ den.ne', add_neg_cancel]

theorem direction {d : V2} (hlo : 10000 ≤ sq2 d) (hhi : sq2 d ≤ 10000 + 1/1000000)
    (jaw : ∀ t : ℝ, 0 < t → t < 1 → ¬ lower (t • d))
    (rail : ∀ t : ℝ, 0 < t → t < 1 → ¬ beam (t • d)) :
    |d.1| < 1/10000 ∧ |d.2 - 100| < 1/10000 := by
  unfold sq2 dot2 at hlo hhi
  have a : |d.1| < 101 := coord_bound (y := d.2) (by norm_num) (by linarith)
  have b : |d.2| < 101 := coord_bound (y := d.1) (by norm_num) (by linarith)
  have avoid := jaw (1/1000) (by norm_num) (by norm_num)
  unfold lower at avoid
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos
    (by norm_num : (0:ℝ) < 1/1000)] at avoid
  have up : 10000000 * |d.1| < d.2 := by
    by_contra! h
    have down : d.2 < -2 * |d.1| := by
      by_contra! hc
      exact avoid ⟨by linarith, by linarith, by linarith, by linarith⟩
    have low : d.2 < -8 := by
      by_contra! hn
      have l : |d.1| < 4 := by linarith
      obtain ⟨l₁,l₂⟩ := abs_lt.mp l
      nlinarith [mul_nonneg (sub_nonneg.mpr l₂.le) (sub_nonneg.mpr l₁.le),
        mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ -d.2 by linarith [abs_nonneg d.1])]
    have den : 0 < -d.2 := by linarith
    let t := 8 / (-d.2)
    have ht : 0 < t := div_pos (by norm_num) den
    have hu : t < 1 := (div_lt_iff₀ den).mpr (by linarith)
    apply rail t ht hu
    unfold beam
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos ht]
    constructor
    · change (8 : ℝ) / (-d.2) * d.2 = -8
      rw [div_neg, neg_mul, div_mul_cancel₀ _ (by linarith : d.2 ≠ 0)]
    · change 8 / (-d.2) * |d.1| ≤ 4
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ den).mpr (by linarith)
  have dx : |d.1| < 1/10000 := by linarith [(abs_lt.mp b).2]
  refine ⟨dx, ?_⟩
  obtain ⟨lo,hi⟩ := abs_lt.mp dx
  have pos : 0 < d.2 := by linarith [abs_nonneg d.1]
  rw [abs_lt]
  constructor
  · by_contra! he
    nlinarith [mul_nonneg (sub_nonneg.mpr hi.le) (sub_nonneg.mpr lo.le),
      mul_nonneg (sub_nonneg.mpr he) pos.le]
  · by_contra! he
    nlinarith [mul_nonneg (sub_nonneg.mpr he) pos.le, sq_nonneg d.1]

def jaws (w h : ℝ) (p : V2) : Prop :=
  ∃ s α β : ℝ, (s = -1 ∨ s = 1) ∧ 0 ≤ α ∧ 0 ≤ β ∧ α+β ≤ 1 ∧
    p = α • ((s,-2) : V2) + β • ((s*w,h) : V2)

private theorem sign_x (x : ℝ) : ∃ s : ℝ, (s = -1 ∨ s = 1) ∧ x = s * |x| := by
  rcases le_total x 0 with hx | hx
  · exact ⟨-1, .inl rfl, by rw [abs_of_nonpos hx]; ring⟩
  · exact ⟨1, .inr rfl, by rw [abs_of_nonneg hx, one_mul]⟩

theorem upper_in_jaws {p : V2} (h : upper p) : jaws 1 (1/2) p := by
  obtain ⟨s,hs,hx⟩ := sign_x p.1
  obtain ⟨x,y,z⟩ := h
  refine ⟨s,(|p.1| - 2*p.2)/5,(4*|p.1| + 2*p.2)/5,hs,by linarith,by linarith,by linarith,?_⟩
  apply Prod.ext <;> simp
  · linear_combination hx
  · ring

theorem lower_in_jaws {p : V2} (h : lower p) : jaws (1/10000000) 1 p := by
  obtain ⟨s,hs,hx⟩ := sign_x p.1
  obtain ⟨x,y,z,w⟩ := h
  refine ⟨s,(10000000*|p.1|-p.2)/10000002,(2*|p.1| + p.2)*10000000/10000002,
    hs,by linarith,by linarith,by linarith [(abs_le.mp y).2],?_⟩
  apply Prod.ext <;> simp
  · linear_combination hx
  · ring

theorem socket {l d a b : V2}
    (lx : |l.1| ≤ 1/10000) (ly : |l.2 + 100| ≤ 1/10000)
    (hlo : 10000 ≤ sq2 d) (hhi : sq2 d ≤ 10000 + 1/1000000)
    (ha : sq2 a = 1/25) (hb : sq2 b = 1/25) (hab : dot2 a b = 0)
    (diag : ∀ t : ℝ, 0 < t → t < 1 →
      ¬ jaws (1/10000000) 1 (t • d) ∧ ¬ beam (t • d) ∧ ¬ jaws 1 (1/2) (l + t • d))
    (pend : ∀ q, OpenTriangle (l+d) (l+d+a) (l+d+b) q → ¬ jaws 1 (1/2) q) :
    l+d = 0 := by
  obtain ⟨dx,dy⟩ := direction hlo hhi
    (fun t h k u => (diag t h k).1 (lower_in_jaws u)) (fun t h k => (diag t h k).2.1)
  apply pinned (l := l) (a := a) (b := b) _ _ _ _ ha hb hab
  · intro t ht hu h
    have e : l+d + t • (l-(l+d)) = l + (1-t) • d := by
      apply Prod.ext <;> simp <;> ring
    rw [e] at h
    exact (diag (1-t) (by linarith) (by linarith)).2.2 (upper_in_jaws h)
  · exact fun q hp h => pend q hp (upper_in_jaws h)
  · simp only [Prod.fst_add]
    linarith [abs_add_le l.1 d.1]
  · simp only [Prod.snd_add]
    obtain ⟨i,j⟩ := abs_le.mp ly
    obtain ⟨k,m⟩ := abs_lt.mp dy
    rw [abs_le]
    constructor <;> linarith
  · linarith
  · linarith [(abs_le.mp ly).2]

end VertexDecision.Socket
