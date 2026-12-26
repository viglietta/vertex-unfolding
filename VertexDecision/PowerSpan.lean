import VertexDecision.VectorCost
import VertexDecision.KernelBound
import Mathlib.Data.Nat.Choose.Sum

noncomputable section
namespace VertexDecision

def PowerSpan (k n : ℕ) (x : ℝ) : Prop :=
  ∃ I : Type, ∃ _ : Fintype I, Fintype.card I ≤ k ∧ ∃ u : I → ℝ, ∀ p : ℕ,
    ∃ a : I → ℤ, (∀ i, |a i| ≤ 2^(n*(p+1))) ∧ x^p = ∑ i, (a i : ℝ) * u i

namespace PowerSpan

variable {k l n m : ℕ} {x y : ℝ}

theorem mono (h : PowerSpan k n x) (a : k ≤ l) (b : n ≤ m) : PowerSpan l m x := by
  obtain ⟨I,t,f,u,r⟩ := h
  refine ⟨I,t,f.trans a,u,fun p => ?_⟩
  obtain ⟨s,v,e⟩ := r p
  exact ⟨s,fun i => (v i).trans (pow_le_pow_right₀ (by norm_num)
    (Nat.mul_le_mul_right _ b)),e⟩

theorem int (x : ℤ) (h : |x| ≤ 2^n) : PowerSpan 1 n (x:ℝ) := by
  refine ⟨Unit,inferInstance,by simp,fun _ => 1,fun p => ⟨fun _ => x^p,fun _ => ?_,by simp⟩⟩
  rw [abs_pow]
  apply (pow_le_pow_left₀ (abs_nonneg _) h p).trans
  rw [pow_mul,pow_succ]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

theorem zero : PowerSpan 1 n 0 := by
  simpa using int 0 (n := n) (by simp)

theorem neg (h : PowerSpan k n x) : PowerSpan k n (-x) := by
  obtain ⟨I,t,f,u,r⟩ := h
  refine ⟨I,t,f,u,fun p => ?_⟩
  obtain ⟨a,b,e⟩ := r p
  refine ⟨fun i => (-1)^p*a i,fun i => by simpa [abs_mul,abs_pow] using b i,?_⟩
  rw [neg_eq_neg_one_mul,mul_pow,e,Finset.mul_sum]
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,mul_assoc]

theorem abs (h : PowerSpan k n x) : PowerSpan k n |x| := by
  rcases le_total 0 x with a|a
  · rwa [abs_of_nonneg a]
  · rw [abs_of_nonpos a]; exact h.neg

theorem sqrt (h : PowerSpan k n x) (kp : 1 ≤ k) : PowerSpan (k+k) n (Real.sqrt x) := by
  rcases le_total 0 x with a|a
  · obtain ⟨I,t,f,u,r⟩ := h
    refine ⟨I ⊕ I,inferInstance,by rw [Fintype.card_sum]; omega,
      Sum.elim u (fun i => u i * Real.sqrt x),fun p => ?_⟩
    rcases Nat.even_or_odd p with ⟨j,rfl⟩|⟨j,rfl⟩
    · obtain ⟨v,b,e⟩ := r j
      refine ⟨Sum.elim v (fun _ => 0),?_,?_⟩
      · rintro (i|i)
        · exact (b i).trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega)))
        exact show |(0:ℤ)| ≤ _ by rw [abs_zero]; positivity
      rw [← two_mul,pow_mul,Real.sq_sqrt a,e,Fintype.sum_sum_type]
      simp
    · obtain ⟨v,b,e⟩ := r j
      refine ⟨Sum.elim (fun _ => 0) v,?_,?_⟩
      · rintro (i|i)
        · exact show |(0:ℤ)| ≤ _ by rw [abs_zero]; positivity
        exact (b i).trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega)))
      rw [pow_succ,pow_mul,Real.sq_sqrt a,e,Fintype.sum_sum_type,Finset.sum_mul]
      simp [mul_assoc]
  rw [Real.sqrt_eq_zero_of_nonpos a]
  exact zero.mono (by omega) le_rfl

private theorem combine {I J : Type} [Fintype I] [Fintype J]
    (a : I → ℤ) (b : J → ℤ) (u : I → ℝ) (v : J → ℝ) :
    (∑ i, (a i:ℝ) * u i) * (∑ j, (b j:ℝ) * v j) =
      ∑ s : I × J, ((a s.1*b s.2 : ℤ):ℝ) * (u s.1 * v s.2) := by
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum,Int.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem mul (h : PowerSpan k n x) (g : PowerSpan l m y) :
    PowerSpan (k*l) (n+m) (x*y) := by
  obtain ⟨I,t,f,u,r⟩ := h
  obtain ⟨J,w,e,v,s⟩ := g
  refine ⟨I × J,inferInstance,by rw [Fintype.card_prod];exact Nat.mul_le_mul f e,
    fun a => u a.1 * v a.2,fun p => ?_⟩
  obtain ⟨a,b,c⟩ := r p
  obtain ⟨d,z,h⟩ := s p
  refine ⟨fun j => a j.1*d j.2,fun j => ?_,?_⟩
  · rw [abs_mul,add_mul,pow_add]
    exact mul_le_mul (b _) (z _) (abs_nonneg _) (by positivity)
  rw [mul_pow,c,h,combine]

theorem add (h : PowerSpan k n x) (g : PowerSpan l m y) :
    PowerSpan (k*l) (n+m+1) (x+y) := by
  obtain ⟨I,t,f,u,r⟩ := h
  obtain ⟨J,w,e,v,s⟩ := g
  refine ⟨I × J,inferInstance,by rw [Fintype.card_prod];exact Nat.mul_le_mul f e,
    fun a => u a.1 * v a.2,fun p => ?_⟩
  choose a b c using r
  choose d z h using s
  refine ⟨fun j => ∑ i ∈ Finset.range (p+1), a i j.1*d (p-i) j.2 * p.choose i,fun j => ?_,?_⟩
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i ∈ Finset.range (p+1), (2:ℤ)^((n+m)*(p+1))*(p.choose i:ℤ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have ip : i ≤ p := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        rw [abs_mul,Int.abs_natCast,abs_mul,add_mul,pow_add]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul
          ((b i _).trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega))))
          ((z (p-i) _).trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega))))
          (abs_nonneg _) (by positivity)
      _ ≤ (2:ℤ)^((n+m+1)*(p+1)) := by
        rw [← Finset.mul_sum,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat,← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by rw [add_mul (n+m),one_mul]; omega)
  rw [add_pow]
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (I × J)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [c,h,combine,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Int.cast_mul]
  ring

theorem sub (h : PowerSpan k n x) (g : PowerSpan l m y) :
    PowerSpan (k*l) (n+m+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

end PowerSpan
end VertexDecision
