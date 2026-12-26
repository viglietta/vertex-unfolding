import Flare.Plane

noncomputable section

namespace Flare

namespace Plane

def det (u v : V2) : ℝ := u.1 * v.2 - u.2 * v.1

theorem sq_nonneg (u : V2) : 0 ≤ sq2 u :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem gram (a b : V2) : det a b ^ 2 = sq2 a * sq2 b - dot2 a b ^ 2 := by
  unfold det sq2 dot2
  ring

private theorem det_bound (a b : V2) : det a b ^ 2 ≤ sq2 a * sq2 b := by
  rw [gram]
  exact sub_le_self _ (_root_.sq_nonneg _)

private theorem det_smul (k : ℝ) (a b : V2) : det (k • a) b = k * det a b := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem sq_smul (k : ℝ) (a : V2) : sq2 (k • a) = k ^ 2 * sq2 a := by
  simp only [sq2, dot2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem det_sub (a b c : V2) : det (a - b) c = det a c - det b c := by
  simp only [det, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem det_flip (a b : V2) : det a b = -det b a := by
  unfold det
  ring

private theorem sq_sum (a b : V2) : sq2 (a + b) + sq2 (a - b) = 2 * (sq2 a + sq2 b) := by
  simp only [sq2, dot2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
  ring

private theorem both_lengths (a b : V2) (h : 0 < det a b ^ 2) : 0 < sq2 a ∧ 0 < sq2 b := by
  have pos := lt_of_lt_of_le h (det_bound a b)
  constructor
  · exact pos_of_mul_pos_left pos (sq_nonneg b)
  · exact pos_of_mul_pos_right pos (sq_nonneg a)

private theorem weighted (a b : V2) (s t : ℝ) (hs : s^2 = sq2 a) (ht : t^2 = sq2 b) :
    sq2 (t • a + s • b) = 2 * (s*t) * (s*t + dot2 a b) := by
  calc
    _ = t^2 * sq2 a + s^2 * sq2 b + 2*t*s*dot2 a b := by
      simp only [sq2, dot2, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      ring
    _ = _ := by rw [← hs, ← ht]; ring


private theorem bisector (B : ℝ) (hB : 0 < B) (a b : V2)
    (neg : dot2 a b < 0) (angle : 49 * (sq2 a * sq2 b) < 64 * (dot2 a b)^2)
    (pos : 0 < det a b ^ 2) :
    ∃ q : V2, sq2 q = (20 * B)^2 ∧
      (∃ r : ℝ, 0 < r ∧ det q b = r * det a b ∧
        (19*B)^2 * sq2 b < r^2 * det a b ^ 2) ∧
      (∃ r : ℝ, 0 < r ∧ det a q = r * det a b ∧
        (19*B)^2 * sq2 a < r^2 * det a b ^ 2) := by
  obtain ⟨ha, hb⟩ := both_lengths a b pos
  let s := Real.sqrt (sq2 a)
  let t := Real.sqrt (sq2 b)
  have hs : s ^ 2 = sq2 a := Real.sq_sqrt ha.le
  have ht : t ^ 2 = sq2 b := Real.sq_sqrt hb.le
  have sp : 0 < s := Real.sqrt_pos.mpr ha
  have tp : 0 < t := Real.sqrt_pos.mpr hb
  have st := mul_pos sp tp
  have prod : (s*t)^2 = sq2 a * sq2 b := by rw [mul_pow, hs, ht]
  have dn : det a b ^ 2 = (s*t - dot2 a b) * (s*t + dot2 a b) := by
    rw [gram, ← prod]
    ring
  have plus : 0 < s*t + dot2 a b := by
    rw [dn] at pos
    exact pos_of_mul_pos_right pos (by linarith only [st, neg])
  have tight : 7 * (s*t) < -8 * dot2 a b := by
    apply (sq_lt_sq₀ (by positivity) (by linarith only [neg])).mp
    rw [mul_pow, prod, mul_pow]
    linarith only [angle]
  let w := t • a + s • b
  have ws : sq2 w = 2 * (s*t) * (s*t + dot2 a b) := weighted a b s t hs ht
  have wp : 0 < sq2 w := by rw [ws]; exact mul_pos (mul_pos (by norm_num) st) plus
  have ratio : 15 * sq2 w < 16 * det a b ^ 2 := by
    rw [ws, dn]
    linarith only [mul_lt_mul_of_pos_right tight plus]
  let k := 20*B / Real.sqrt (sq2 w)
  have kp : 0 < k := div_pos (by positivity) (Real.sqrt_pos.mpr wp)
  have norm : k^2 * sq2 w = (20*B)^2 := by
    unfold k
    rw [div_pow, Real.sq_sqrt wp.le, div_mul_cancel₀ _ wp.ne']
  have est : (19*B)^2 < k^2 * det a b ^ 2 := by
    linarith only [mul_lt_mul_of_pos_left ratio (sq_pos_of_pos kp), norm, _root_.sq_nonneg B]
  refine ⟨k • w, (sq_smul _ _).trans norm, ⟨k*t, mul_pos kp tp, ?_, ?_⟩,
      ⟨k*s, mul_pos kp sp, ?_, ?_⟩⟩
  · rw [det_smul]
    simp only [w, det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · rw [mul_pow k t, ht]
    linarith only [mul_lt_mul_of_pos_right est hb]
  · rw [det_flip, det_smul]
    simp only [w, det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · rw [mul_pow k s, hs]
    linarith only [mul_lt_mul_of_pos_right est ha]


private theorem pos_ratio (n d r : ℝ) (hd : 0 < d^2) (hr : 0 < r)
    (h : (n - r*d)^2 < r^2 * d^2) : 0 < n / d := by
  have nd : 0 < n * d := by
    apply pos_of_mul_pos_left _ hr.le
    linarith only [h, _root_.sq_nonneg n]
  have hd' : d ≠ 0 := by intro he; rw [he] at hd; norm_num at hd
  rw [show n / d = n * d / d^2 by field_simp]
  exact div_pos nd hd

private theorem ratio_lt_one (n d : ℝ) (h : n^2 < d^2) : n / d < 1 := by
  have hd : 0 < d^2 := lt_of_le_of_lt (_root_.sq_nonneg _) h
  have h' : (n / d)^2 < 1 := by
    rw [div_pow]
    exact (div_lt_one hd).mpr h
  linarith only [h', _root_.sq_nonneg (n / d - 1)]

private theorem barycentric (a b y : V2) (hd : det a b ≠ 0) :
    y = (det y b / det a b) • a + (det a y / det a b) • b := by
  apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] <;> field_simp <;> unfold det <;> ring

private theorem ratios (a b y : V2) :
    det y b / det a b + det a y / det a b = det y (b - a) / det a b := by
  rw [← add_div]
  congr 1
  simp only [det, Prod.fst_sub, Prod.snd_sub]
  ring

theorem inscribed (B : ℝ) (hB : 0 < B) (p u v : V2) (h : Wide B p u v) :
    ∃ q : V2, sq2 q = (20*B)^2 ∧
      ∀ x, sq2 ((x - p) - q) ≤ (19*B)^2 → OpenTriangle p u v x := by
  let a := u - p
  let b := v - p
  obtain ⟨neg, angle, height⟩ := h
  have hd : (100 * B)^2 * sq2 (b - a) < det a b ^ 2 := by rw [gram]; exact height
  have pos : 0 < det a b ^ 2 := lt_of_le_of_lt
    (mul_nonneg (_root_.sq_nonneg _) (sq_nonneg _)) hd
  have dn : det a b ≠ 0 := by intro he; rw [he] at pos; norm_num at pos
  obtain ⟨q, hq, ⟨r,hr,er,dr⟩, ⟨s,hs,es,ds⟩⟩ := bisector B hB a b neg angle pos
  refine ⟨q, hq, ?_⟩
  intro x close
  let y := x - p
  change sq2 (y - q) ≤ (19*B)^2 at close
  have hy : sq2 y ≤ (100*B)^2 := by
    have e := sq_sum (y - q) q
    rw [sub_add_cancel] at e
    linarith only [e, sq_nonneg (y - q - q), hq, close, _root_.sq_nonneg B]
  refine ⟨det y b / det a b, det a y / det a b, ?_, ?_, ?_, ?_⟩
  · apply pos_ratio _ _ r pos hr
    rw [← er, ← det_sub]
    exact lt_of_le_of_lt ((det_bound _ _).trans
      (mul_le_mul_of_nonneg_right close (sq_nonneg _))) dr
  · apply pos_ratio _ _ s pos hs
    rw [← es, det_flip a y, det_flip a q, neg_sub_neg, sub_sq_comm, ← det_sub]
    exact lt_of_le_of_lt ((det_bound _ _).trans
      (mul_le_mul_of_nonneg_right close (sq_nonneg _))) ds
  · rw [ratios]
    exact ratio_lt_one _ _ (lt_of_le_of_lt ((det_bound _ _).trans
      (mul_le_mul_of_nonneg_right hy (sq_nonneg _))) hd)
  · rw [add_assoc]
    change x = p + ((det y b / det a b) • a + (det a y / det a b) • b)
    rw [← barycentric a b y dn, show y = x - p from rfl, add_comm p, sub_add_cancel]


private theorem three_distances (a b c : V2) :
    sq2 (a-b) + sq2 (a-c) + sq2 (b-c) + sq2 (a+b+c) =
      3 * (sq2 a + sq2 b + sq2 c) := by
  simp only [sq2, dot2, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  ring

theorem nearby (B : ℝ) (q : Fin 3 → V2) (hq : ∀ i, sq2 (q i) = (20 * B)^2) :
    ∃ i j, i ≠ j ∧ sq2 (q i - q j) ≤ 1200 * B^2 := by
  by_cases h : sq2 (q 0 - q 1) ≤ 1200 * B^2
  · exact ⟨0,1,by decide,h⟩
  by_cases g : sq2 (q 0 - q 2) ≤ 1200 * B^2
  · exact ⟨0,2,by decide,g⟩
  refine ⟨1,2,by decide,?_⟩
  linarith only [h, g, three_distances (q 0) (q 1) (q 2), sq_nonneg (q 0 + q 1 + q 2),
    hq 0, hq 1, hq 2]

private theorem weighted_bound (a b : V2) :
    80 * sq2 ((2⁻¹ : ℝ) • a + b) + sq2 (a - (40 : ℝ) • b) = 21 * sq2 a + 1680 * sq2 b := by
  simp only [sq2, dot2, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, smul_eq_mul]
  ring

theorem meets (B : ℝ) (o p u v : V2) (h : sq2 (p - o) ≤ B^2)
    (d : sq2 (u - v) ≤ 1200 * B^2) :
    sq2 (((o + (2⁻¹ : ℝ) • (u + v)) - p) - u) ≤ (19 * B)^2 := by
  have rev (x y : V2) : sq2 (y - x) = sq2 (x - y) := by
    simp only [sq2, dot2, Prod.fst_sub, Prod.snd_sub]
    ring
  have e : ((o + (2⁻¹ : ℝ) • (u + v)) - p) - u = (2⁻¹ : ℝ) • (v - u) + (o - p) := by
    apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
      Prod.snd_add, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
  rw [e]
  linarith only [h, d, rev p o, rev u v, weighted_bound (v - u) (o - p),
    sq_nonneg ((v - u) - (40 : ℝ) • (o - p)), _root_.sq_nonneg B]

end Plane

theorem packing (B : ℝ) (hB : 0 < B) (o : V2) (p u v : Fin 3 → V2)
    (near : ∀ i, sq2 (p i - o) ≤ B^2) (wide : ∀ i, Wide B (p i) (u i) (v i)) :
    ∃ i j, i ≠ j ∧ ∃ x, OpenTriangle (p i) (u i) (v i) x ∧ OpenTriangle (p j) (u j) (v j) x := by
  have disks := fun i => Plane.inscribed B hB (p i) (u i) (v i) (wide i)
  choose q hq ball using disks
  obtain ⟨i, j, ne, close⟩ := Plane.nearby B q hq
  refine ⟨i, j, ne, o + (2⁻¹ : ℝ) • (q i + q j), ball i _ ?_, ball j _ ?_⟩
  · exact Plane.meets B o (p i) (q i) (q j) (near i) close
  · rw [add_comm (q i) (q j)]
    apply Plane.meets B o (p j) (q j) (q i) (near j)
    rwa [show sq2 (q j - q i) = sq2 (q i - q j) by
      simp only [sq2, dot2, Prod.fst_sub, Prod.snd_sub]
      ring]

end Flare

