import VertexDecision.PowerSpan

noncomputable section
namespace VertexDecision.PowerSpan
open RealSystem

variable {k n : ℕ} {x : ℝ}

theorem relation (h : PowerSpan k n x) :
    ∃ c : Fin (2*k+1) → ℤ, (∃ i, c i ≠ 0) ∧
      (∀ i, |c i| ≤ (height (2*k+1) (2^(n*(2*k+1))) : ℤ)) ∧
      ∑ i, (c i : ℝ)*x^i.val = 0 := by
  obtain ⟨I,t,f,u,r⟩ := h
  choose a b e using fun i : Fin (2*k+1) => r i.val
  have bound (i : Fin (2*k+1)) (j : I) :
      |a i j| ≤ ((2^(n*(2*k+1)) : ℕ):ℤ) := by
    push_cast
    exact (b i j).trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left n i.isLt))
  obtain ⟨c,v,b,d⟩ := short_kernel a _ bound (by rw [Fintype.card_fin]; omega)
  refine ⟨c,v,by rwa [Fintype.card_fin] at b,?_⟩
  simp only [e,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.sum_mul]
  have z : ∑ i, (c i:ℝ)*a i j = 0 := by exact_mod_cast d j
  rw [z,zero_mul]

theorem dominates {p : ℕ} {s : ℝ} (c : Fin p → ℤ) (H : ℝ) (q : Fin p)
    (ne : c q ≠ 0) (b : ∀ i, |(c i:ℝ)| ≤ H) (px : x ≠ 0) (ps : 0 ≤ s)
    (d : ∀ i, i ≠ q → c i ≠ 0 → s * |x|^i.val ≤ |x|^q.val)
    (z : ∑ i, (c i:ℝ)*x^i.val = 0) : s ≤ p*H := by
  have a : (1:ℤ) ≤ |c q| := by have := abs_pos.mpr ne; omega
  have one : (1:ℝ) ≤ |(c q:ℝ)| := by exact_mod_cast a
  have hp := (abs_nonneg _).trans (b q)
  let T := Finset.univ.erase q
  let f := fun i : Fin p => (c i:ℝ)*x^i.val
  have M := pow_pos (abs_pos.mpr px) q.val
  have main : |x|^q.val ≤ |f q| := by
    unfold f
    rw [abs_mul,abs_pow]
    exact le_mul_of_one_le_left M.le one
  have cancel : (∑ i ∈ T, f i) = -f q := by
    rw [eq_neg_iff_add_eq_zero,Finset.sum_erase_add _ _ (Finset.mem_univ q)]
    exact z
  have lim (i : Fin p) (e : i ∈ T) : s * |f i| ≤ H * |x|^q.val := by
    unfold f
    rw [abs_mul,abs_pow,mul_left_comm]
    by_cases u : c i = 0
    · simp only [u,Int.cast_zero,abs_zero,zero_mul]
      exact mul_nonneg hp M.le
    exact mul_le_mul (b i) (d i (Finset.mem_erase.mp e).1 u) (by positivity) hp
  have card : (T.card:ℝ) ≤ p := by
    have t := Finset.card_le_univ T
    rw [Fintype.card_fin] at t
    exact_mod_cast t
  apply le_of_mul_le_mul_right _ M
  calc
    _ ≤ s * |f q| := mul_le_mul_of_nonneg_left main ps
    _ = s * |∑ i ∈ T, f i| := by rw [cancel,abs_neg]
    _ ≤ s * ∑ i ∈ T, |f i| := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) ps
    _ = ∑ i ∈ T, s * |f i| := Finset.mul_sum _ _ _
    _ ≤ ∑ _ ∈ T, H * |x|^q.val := Finset.sum_le_sum lim
    _ = T.card * (H * |x|^q.val) := by simp
    _ ≤ (p:ℝ) * (H * |x|^q.val) := mul_le_mul_of_nonneg_right card (mul_nonneg hp M.le)
    _ = _ := by ring

def radius (k n : ℕ) := 2 + 4*k + n*(2*k+1)

theorem radius_bound (k n : ℕ) :
    ((2*k+1:ℕ):ℝ) * height (2*k+1) (2^(n*(2*k+1))) ≤ 2^(radius k n) := by
  let d := 2*k
  let B := n*(2*k+1)
  have p : 0 < (d+1)*2^B := by positivity
  have l : d+1 ≤ 2^d := Nat.lt_two_pow_self
  suffices (d+1)*height (d+1) (2^B) ≤ 2^(radius k n) by exact_mod_cast this
  calc
    _ ≤ (d+1)*(4*((d+1)*2^B)) := Nat.mul_le_mul_left _ (by unfold height;rw [mul_assoc];omega)
    _ ≤ 2^d*(4*(2^d*2^B)) := Nat.mul_le_mul l (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ l))
    _ = 2^d*(2^2*(2^d*2^B)) := rfl
    _ = _ := by rw [← pow_add,← pow_add,← pow_add];congr 1;unfold radius B d;omega

theorem le (h : PowerSpan k n x) : |x| ≤ 2^(radius k n) := by
  by_cases t : |x| ≤ 1
  · exact t.trans (one_le_pow₀ (by norm_num))
  have big := lt_of_not_ge t
  obtain ⟨c,⟨i,ci⟩,b,z⟩ := h.relation
  let U := Finset.univ.filter fun j => c j ≠ 0
  obtain ⟨q,hq,mx⟩ := Finset.exists_max_image U Fin.val
    (show U.Nonempty from ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ci⟩⟩)
  apply le_trans _ (radius_bound k n)
  apply dominates c _ q (Finset.mem_filter.mp hq).2 (fun j => by exact_mod_cast b j)
    (abs_pos.mp (zero_lt_one.trans big)) (abs_nonneg _) _ z
  intro j ne e
  have r := mx j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
  rw [mul_comm,← pow_succ]
  exact pow_le_pow_right₀ big.le (lt_of_le_of_ne r (fun u => ne (Fin.ext u)))

theorem inv_le (h : PowerSpan k n x) : |x|⁻¹ ≤ 2^(radius k n) := by
  by_cases t : |x|⁻¹ ≤ 1
  · exact t.trans (one_le_pow₀ (by norm_num))
  have big := lt_of_not_ge t
  have px := inv_pos.mp (zero_lt_one.trans big)
  have small : |x| ≤ 1 := by
    by_contra! v
    exact t (inv_le_one_of_one_le₀ v.le)
  obtain ⟨c,⟨i,ci⟩,b,z⟩ := h.relation
  let U := Finset.univ.filter fun j => c j ≠ 0
  obtain ⟨q,hq,mx⟩ := Finset.exists_min_image U Fin.val
    (show U.Nonempty from ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ci⟩⟩)
  apply le_trans _ (radius_bound k n)
  apply dominates c _ q (Finset.mem_filter.mp hq).2 (fun j => by exact_mod_cast b j)
    (abs_pos.mp px) (inv_nonneg.mpr px.le) _ z
  intro j ne e
  have r := mx j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
  rw [inv_mul_le_iff₀ px,← pow_succ']
  exact pow_le_pow_of_le_one px.le small (lt_of_le_of_ne r (fun u => ne (Fin.ext u.symm)))

end VertexDecision.PowerSpan
