import VertexDecision.RatGrid

namespace VertexDecision.Dyadic

def tol (m : ℕ) : ℚ := (2^m:ℚ)⁻¹

def root (m : ℕ) (x : ℚ) : ℚ :=
  (Nat.sqrt ⌊x*(2^m)^2⌋₊:ℚ)/2^m

@[simp] theorem tol_cast (m : ℕ) : (tol m:ℝ) = (2^m:ℝ)⁻¹ := by simp [tol]

theorem root_window (m : ℕ) (x : ℚ) :
    (root m x : ℝ) ≤ Real.sqrt x ∧ Real.sqrt x < (root m x:ℝ) + (2^m:ℝ)⁻¹ := by
  let n := ⌊x*(2^m)^2⌋₊
  have d : 0 < (2:ℝ)^m := by positivity
  have z : (root m x:ℝ) = (Nat.sqrt n:ℝ)/2^m := by simp [root,n]
  rw [z]
  rcases le_total x 0 with h|h
  · have q : n = 0 := Nat.floor_eq_zero.mpr
      ((mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)).trans_lt zero_lt_one)
    rw [q,Real.sqrt_eq_zero_of_nonpos (by exact_mod_cast h)]
    simp only [Nat.sqrt_zero,Nat.cast_zero,zero_div,zero_add,le_refl,true_and]
    positivity
  have a : (Nat.sqrt n:ℝ)^2 ≤ (x:ℝ)*(2^m)^2 := by
    exact_mod_cast (show (Nat.sqrt n:ℚ)^2 ≤ x*(2^m)^2 from
      (show (Nat.sqrt n:ℚ)^2 ≤ n by exact_mod_cast Nat.sqrt_le' n).trans
      (Nat.floor_le (mul_nonneg h (sq_nonneg _))))
  have b : (x:ℝ)*(2^m)^2 < ((Nat.sqrt n:ℝ)+1)^2 := by
    exact_mod_cast (show x*(2^m)^2 < ((Nat.sqrt n:ℚ)+1)^2 from
      (show x*(2^m)^2 < (n:ℚ)+1 from Nat.lt_floor_add_one _).trans_le (by
        exact_mod_cast (show n+1 ≤ (n.sqrt+1)^2 from Nat.lt_succ_sqrt' n)))
  have hx : (0:ℝ) ≤ x := by exact_mod_cast h
  have e : (Real.sqrt (x:ℝ)*2^m)^2 = (x:ℝ)*(2^m)^2 := by rw [mul_pow,Real.sq_sqrt hx]
  rw [← e] at a b
  constructor
  · exact (div_le_iff₀ d).mpr (le_of_sq_le_sq a (by positivity))
  rw [← one_div,← add_div,lt_div_iff₀ d]
  exact lt_of_pow_lt_pow_left₀ _ (by positivity) b

theorem root_cost {x : ℚ} {n : ℕ} (a : SmallRat n (x:ℝ)) (m : ℕ) :
    SmallRat (n+m+m) (root m x:ℝ) := by
  let i := Nat.sqrt ⌊x*(2^m)^2⌋₊
  have h : (i:ℝ)/2^m ≤ Real.sqrt (x:ℝ) := by simpa [i,root] using (root_window m x).1
  have p : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have z : Real.sqrt (x:ℝ) ≤ 2^n :=
    Real.sqrt_le_iff.mpr ⟨by positivity,(le_abs_self _).trans (a.le.trans (by nlinarith))⟩
  have b : (i:ℝ) ≤ 2^(n+m) := by rw [pow_add];exact (div_le_iff₀ (by positivity)).mp (h.trans z)
  simpa [root,i] using (SmallRat.nat i (n := n+m) (by exact_mod_cast b)).div (SmallRat.power m)

theorem sqrt_close {x y t : ℝ} (p : 0 ≤ t) (k : |x-y| ≤ t^2) :
    |Real.sqrt x - Real.sqrt y| ≤ t := by
  have d (x y : ℝ) (h : x-y ≤ t^2) : Real.sqrt x ≤ Real.sqrt y + t := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have s : y ≤ (Real.sqrt y)^2 := by
      rcases le_total 0 y with a|a
      · rw [Real.sq_sqrt a]
      exact a.trans (sq_nonneg _)
    nlinarith [mul_nonneg (Real.sqrt_nonneg y) p]
  exact abs_sub_le_iff.mpr ⟨by linarith [d x y (le_trans (le_abs_self _) k)],
    by linarith [d y x (by rw [abs_sub_comm] at k; exact (le_abs_self _).trans k)]⟩

end VertexDecision.Dyadic
