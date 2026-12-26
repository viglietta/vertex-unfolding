import VertexDecision.VectorCost

noncomputable section
namespace VertexDecision.SmallRat

variable {n m : ℕ} {x y : ℝ}

theorem power (n : ℕ) : SmallRat n (2^n) := by
  simpa using (two.pow n)

theorem probes (top : |x| ≤ 2^n) (gap : (2^n:ℝ)⁻¹ ≤ y-x) (m : ℕ) :
    ∃ f : Fin m → ℝ, Function.Injective f ∧ ∀ i, x < f i ∧ f i < y ∧ SmallRat (2*n+m+1) (f i) := by
  let B := (2:ℝ)^(n+m)
  have bp : 0 < B := by unfold B;positivity
  let a (i : Fin m) : ℤ := ⌊x*B⌋ + 1 + i.val
  let f (i : Fin m) := (a i:ℝ)/B
  have mb : (m:ℝ) < 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m))
  have ly : (m:ℝ) < (y-x)*B := by
    apply mb.trans_le
    have h := mul_le_mul_of_nonneg_right gap bp.le
    unfold B at h
    unfold B
    rw [pow_add]
    rwa [pow_add,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul] at h
  refine ⟨f,?_,fun i => ?_⟩
  · intro i j h
    have eq := (div_left_inj₀ bp.ne').mp h
    have k : a i = a j := by exact_mod_cast eq
    exact Fin.ext (by unfold a at k; omega)
  have lim : x*B < (a i:ℝ) ∧ (a i:ℝ) ≤ x*B + m := by
    have j : (i.val:ℝ)+1 ≤ m := by exact_mod_cast i.isLt
    unfold a
    push_cast
    constructor <;> linarith [Int.floor_le (x*B),Int.lt_floor_add_one (x*B),Nat.cast_nonneg (α:=ℝ) i.val]
  refine ⟨(lt_div_iff₀ bp).mpr lim.1,(div_lt_iff₀ bp).mpr (by linarith [lim.2]),a i,
    (2:ℤ)^(n+m),by positivity,?_,?_,by simp [f,B]⟩
  · have l : (m:ℝ) ≤ 2^n*B := by
      apply mb.le.trans
      unfold B
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have k : |(a i:ℝ)| ≤ 2^(2*n+m+1) := by
      rw [show 2*n+m+1 = n+(n+m)+1 by omega,pow_succ,pow_add]
      change |(a i:ℝ)| ≤ 2^n*B*2
      rw [abs_le]
      constructor <;> linarith [mul_le_mul_of_nonneg_right (abs_le.mp top).1 bp.le,
        mul_le_mul_of_nonneg_right (abs_le.mp top).2 bp.le,lim.1,lim.2]
    exact_mod_cast k
  rw [abs_of_pos (by positivity)]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end VertexDecision.SmallRat
