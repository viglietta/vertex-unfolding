import VertexDecision.DyadicRoot
import VertexDecision.SmallRoot

namespace VertexDecision.Dyadic
open SmallRoot

def recInv (b : ℕ) (q : ℚ) := if |q| < tol (b+1) then 0 else q⁻¹

variable {m a b : ℕ} {x y u v : ℝ}

theorem half (m : ℕ) : (2^(m+1):ℝ)⁻¹ + (2^(m+1):ℝ)⁻¹ = (2^m:ℝ)⁻¹ := by
  rw [pow_succ];field_simp;ring

theorem inv_error {q : ℚ} (gap : x ≠ 0 → (2^b:ℝ)⁻¹ ≤ |x|)
    (p : |(q:ℝ) - x| ≤ (2^(m+b+b+2):ℝ)⁻¹) :
    |(recInv b q:ℝ) - x⁻¹| ≤ (2^m:ℝ)⁻¹ := by
  have r := p.trans_lt (inv_strictAnti₀ (by positivity)
    (pow_lt_pow_right₀ (by norm_num) (show b+1 < m+b+b+2 by omega)) :
    (2^(m+b+b+2):ℝ)⁻¹ < (2^(b+1):ℝ)⁻¹)
  by_cases h : x = 0
  · rw [h,sub_zero] at r
    have t : |q| < tol (b+1) := by
      have w : |(q:ℝ)| < (tol (b+1):ℝ) := by rwa [tol_cast]
      exact_mod_cast w
    rw [recInv,ite_eq_left t,h,inv_zero,Rat.cast_zero,sub_zero,abs_zero]
    positivity
  have lo := gap h
  have z : (2^(b+1):ℝ)⁻¹ ≤ |(q:ℝ)| := by
    linarith [show |x| ≤ |x-q| + |(q:ℝ)| by simpa using abs_sub_le x (q:ℝ) 0,abs_sub_comm (q:ℝ) x,half b]
  have g : ¬ |q| < tol (b+1) := by
    have w : (tol (b+1):ℝ) ≤ |(q:ℝ)| := by rwa [tol_cast]
    exact not_lt_of_ge (by exact_mod_cast w)
  have nz := abs_pos.mp (lt_of_lt_of_le (by positivity) z)
  rw [recInv,ite_eq_right g,Rat.cast_inv,inv_sub_inv nz h,abs_div,abs_mul,abs_sub_comm]
  apply (div_le_iff₀ (mul_pos (abs_pos.mpr nz) (abs_pos.mpr h))).mpr
  refine p.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul z lo
    (by positivity) (abs_nonneg _)) (by positivity)))
  rw [← mul_inv,← mul_inv,← pow_add,← pow_add]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

theorem mul_error (hx : |x| ≤ 2^a) (hy : |y| ≤ 2^b)
    (p : |u - x| ≤ (2^(m+a+b+2):ℝ)⁻¹) (q : |v - y| ≤ (2^(m+a+b+2):ℝ)⁻¹) :
    |u*v-x*y| ≤ (2^m:ℝ)⁻¹ := by
  have z : |v| ≤ 2^(b+1) := by
    have r := q.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
    rw [pow_succ];linarith [show |v| ≤ |v-y| + |y| by simpa using abs_sub_le v y 0,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=b)]
  have r (k : ℕ) (le : k ≤ a+b+1) :
      (2^(m+a+b+2):ℝ)⁻¹ * 2^k ≤ (2^(m+1):ℝ)⁻¹ := by
    rw [inv_mul_le_iff₀ (by positivity),← div_eq_mul_inv,le_div_iff₀ (by positivity),← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [show u*v-x*y = (u-x)*v + (v-y)*x by ring,← half m]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_mul p z (abs_nonneg _) (by positivity)).trans (r _ (by omega)))
    ((mul_le_mul q hx (abs_nonneg _) (by positivity)).trans (r _ (by omega)))

theorem sqrt_error {q : ℚ} (p : |(q:ℝ) - x| ≤ (2^((m+1)*2):ℝ)⁻¹) :
    |(root (m+1) q:ℝ) - Real.sqrt x| ≤ (2^m:ℝ)⁻¹ := by
  obtain ⟨l,h⟩ := root_window (m+1) q
  rw [pow_mul,← inv_pow] at p
  rw [← half m]
  apply (abs_sub_le _ (Real.sqrt q) _).trans
  exact add_le_add (by rw [abs_of_nonpos (sub_nonpos.mpr l)];linarith)
    (sqrt_close (by positivity) p)

end VertexDecision.Dyadic
