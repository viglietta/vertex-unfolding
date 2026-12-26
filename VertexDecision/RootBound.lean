import VertexDecision.Energy
import Mathlib.Data.Fintype.Prod

noncomputable section
namespace VertexDecision.RealSystem

abbrev Degrees (D : ℕ) := Fin (D+1) × Fin (D+1)

def eval2 (D : ℕ) (c : Degrees D → ℤ) (x t : ℝ) : ℝ :=
  ∑ p, (c p : ℝ) * x ^ p.1.val * t ^ p.2.val

private theorem leading (D : ℕ) (c : Degrees D → ℤ) (hn : ∃ p, c p ≠ 0) :
    ∃ q, c q ≠ 0 ∧ ∀ p, p ≠ q → c p ≠ 0 →
      p.2.val < q.2.val ∨ (p.2.val = q.2.val ∧ p.1.val < q.1.val) := by
  let S := Finset.univ.filter fun p => c p ≠ 0
  obtain ⟨z,hz⟩ := hn
  have nonempty : S.Nonempty := ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩⟩
  obtain ⟨a,ha,m⟩ := Finset.exists_max_image S (fun i => i.2.val) nonempty
  let R := S.filter fun p => p.2.val = a.2.val
  obtain ⟨q,hq,k⟩ := Finset.exists_max_image R (fun i => i.1.val)
    (show R.Nonempty from ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩)
  obtain ⟨h,eq⟩ := Finset.mem_filter.mp hq
  refine ⟨q,(Finset.mem_filter.mp h).2,?_⟩
  intro p ne hp
  have ps : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩
  rcases (m p ps).lt_or_eq with lt|same
  · exact .inl (lt.trans_eq eq.symm)
  · have v := k p (Finset.mem_filter.mpr ⟨ps,same⟩)
    exact .inr ⟨same.trans eq.symm,v.lt_of_ne fun e =>
      ne (Prod.ext (Fin.ext e) (Fin.ext (same.trans eq.symm)))⟩

private theorem below (D : ℕ) (p q : Degrees D) {X C t : ℝ}
    (one : 1 ≤ X) (cap : X ≤ C) (late : C^(D+1) ≤ t)
    (h : p.2.val < q.2.val ∨ (p.2.val = q.2.val ∧ p.1.val < q.1.val)) :
    X * X^p.1.val * t^p.2.val ≤ X^q.1.val * t^q.2.val := by
  have tc : 1 ≤ t := (one_le_pow₀ (one.trans cap)).trans late
  have tp := zero_le_one.trans tc
  have xp := zero_le_one.trans one
  rw [mul_comm X,← pow_succ]
  rcases h with h|⟨e,h⟩
  · have low : X^(p.1.val+1) ≤ t :=
      ((pow_le_pow_left₀ xp cap _).trans
        (pow_le_pow_right₀ (one.trans cap) p.1.isLt)).trans late
    calc
      _ ≤ t*t^p.2.val := mul_le_mul_of_nonneg_right low (by positivity)
      _ = t^(p.2.val+1) := by rw [pow_succ',mul_comm]
      _ ≤ t^q.2.val := pow_le_pow_right₀ tc h
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ one)
  · rw [e]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one h) (by positivity)

theorem eval2_sharp (D : ℕ) (c : Degrees D → ℤ) (H C : ℝ)
    (hn : ∃ p, c p ≠ 0) (hb : ∀ p, |(c p : ℝ)| ≤ H) (hc : 1 ≤ C)
    (t : ℝ) (ht : C^(D+1) ≤ t) (x : ℝ) (hx : |x| ≤ C) (e : eval2 D c x t = 0) :
    |x| ≤ ((D : ℝ)+1)^2*H := by
  obtain ⟨q,hq,top⟩ := leading D c hn
  have z : (1 : ℤ) ≤ |c q| := by
    have a := abs_pos.mpr hq
    omega
  have one : (1 : ℝ) ≤ |(c q : ℝ)| := by exact_mod_cast z
  have large := one.trans (hb q)
  have hn' := zero_le_one.trans large
  have scale : (1 : ℝ) ≤ ((D:ℝ)+1)^2 * H :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) large
  by_cases small : |x| ≤ 1
  · exact small.trans scale
  have xp := lt_of_not_ge small
  have tp : 0 < t := lt_of_lt_of_le zero_lt_one ((one_le_pow₀ hc).trans ht)
  let S := Finset.univ.erase q
  let f (p : Degrees D) := (c p : ℝ)*x^p.1.val*t^p.2.val
  let M := |x|^q.1.val*t^q.2.val
  have mp : 0 < M := by
    unfold M
    have := zero_lt_one.trans xp
    positivity
  have weight (p : Degrees D) (hp : p ∈ S) : |x| * |f p| ≤ H*M := by
    by_cases hz : c p = 0
    · simp [f,hz]
      positivity
    have ls := below D p q xp.le hx ht (top p (Finset.mem_erase.mp hp).1 hz)
    calc
      _ = |(c p : ℝ)| * (|x| * |x|^p.1.val * t^p.2.val) := by
        simp only [f,abs_mul,abs_pow,abs_of_pos tp]
        ring
      _ ≤ _ := mul_le_mul (hb p) ls (by positivity) hn'
  have cancellation : (∑ p ∈ S, f p) = - f q := by
    rw [eq_neg_iff_add_eq_zero,Finset.sum_erase_add _ _ (Finset.mem_univ q)]
    exact e
  have lead : M ≤ |f q| := by
    simp only [f,abs_mul,abs_pow,abs_of_pos tp,mul_assoc]
    exact le_mul_of_one_le_left mp.le one
  have n : (S.card : ℝ) ≤ ((D:ℝ)+1)^2 := by
    have p := Finset.card_le_univ S
    simp only [Degrees,Fintype.card_prod,Fintype.card_fin] at p
    rw [pow_two]
    exact_mod_cast p
  apply le_of_mul_le_mul_right _ mp
  calc
    |x| * M ≤ |x| * |f q| := mul_le_mul_of_nonneg_left lead (abs_nonneg _)
    _ = |x| * |∑ p ∈ S, f p| := by rw [cancellation,abs_neg]
    _ ≤ |x| * ∑ p ∈ S, |f p| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    _ = ∑ p ∈ S, |x| * |f p| := Finset.mul_sum _ _ _
    _ ≤ ∑ _ ∈ S, H*M := Finset.sum_le_sum weight
    _ = (S.card : ℝ)*(H*M) := by simp
    _ ≤ ((D:ℝ)+1)^2*(H*M) := mul_le_mul_of_nonneg_right n (by positivity)
    _ = _ := by ring

theorem eval2_bound (D : ℕ) (c : Degrees D → ℤ) (H C : ℝ)
    (hn : ∃ p, c p ≠ 0) (hb : ∀ p, |(c p : ℝ)| ≤ H) (hc : 1 ≤ C) :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ t → ∀ x : ℝ, |x| ≤ C → eval2 D c x t = 0 →
      |x| ≤ 2 * ((D:ℝ)+1)^2 * H + 2 := by
  refine ⟨C^(D+1),?_⟩
  intro t ht x hx h
  have k := eval2_sharp D c H C hn hb hc t ht x hx h
  linarith only [abs_nonneg x,k]

end VertexDecision.RealSystem
