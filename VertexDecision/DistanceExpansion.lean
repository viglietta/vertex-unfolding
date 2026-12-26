import VertexDecision.Witness

noncomputable section
namespace VertexDecision.RealSystem.Distance

variable {V : Type}

def coeff (G : List (Gate V)) (p : Choice G) : ℤ :=
  rc (G.get p.1) p.2.1 * rc (G.get p.1) p.2.2

def term (G : List (Gate V)) (p : Choice G) : List V :=
  rl (G.get p.1) p.2.1 ++ rl (G.get p.1) p.2.2

theorem coeff_le (G : List (Gate V)) (p : Choice G) : |coeff G p| ≤ 1 := by
  have b (g : Gate V) (i : Fin 3) : |rc g i| ≤ 1 := by
    cases g <;> fin_cases i <;> norm_num [rc]
  rw [coeff,abs_mul]
  exact (mul_le_mul (b _ _) (b _ _) (abs_nonneg _) zero_le_one).trans (by norm_num)

theorem term_le (G : List (Gate V)) (p : Choice G) : (term G p).length ≤ 4 := by
  have b (g : Gate V) (i : Fin 3) : (rl g i).length ≤ 2 := by
    cases g <;> fin_cases i <;> simp [rl]
  rw [term,List.length_append]
  exact Nat.add_le_add (b _ _) (b _ _)

theorem squares_expansion (G : List (Gate V)) (x : V → ℝ) :
    sumSquares G x = ∑ p : Choice G, (coeff G p : ℝ)*word x (term G p) := by
  have get (f : Gate V → ℝ) : (G.map f).sum = ∑ j : Fin G.length, f (G.get j) := by
    rw [← List.sum_ofFn]
    have e : List.ofFn (fun j : Fin G.length => f (G.get j)) = G.map f := by
      apply List.ext_getElem <;> simp
    rw [e]
  rw [sumSquares,get,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [residual_eq,pow_two,Finset.sum_mul,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp [coeff,term,word]
  ring

variable [Fintype V] [DecidableEq V]

theorem expand (G : List (Gate V)) (D : ℕ) (j k : ℕ) (l : List V)
    (h : l.length + 4*k+j ≤ D) :
    ∃ A : Row V D → ℤ, (∀ r, |A r| ≤ (radix G:ℤ)^(l.length+5*k)) ∧
      ∀ x t, Critical G x t →
        sumSquares G x ^ k * word x l*t^j = ∑ r, (A r : ℝ)*basis x t r := by
  induction k generalizing l with
  | zero =>
    simpa using expand_word G D l j (by omega)
  | succ k ih =>
    have step (p : Choice G) := ih (term G p ++ l)
      (by rw [List.length_append]; have := term_le G p; omega)
    choose A lim rep using step
    refine ⟨fun i => ∑ p, coeff G p * A p i,?_,?_⟩
    · intro i
      have base : (1:ℤ) ≤ radix G := by unfold radix; omega
      have size : Fintype.card (Choice G) = G.length*9 := by
        simp [Choice,Fintype.card_prod]
      let N := l.length + 5*k + 4
      have bound (p : Choice G) : |coeff G p * A p i| ≤ (radix G:ℤ)^N := by
        rw [abs_mul]
        have small := (lim p i).trans (pow_le_pow_right₀ base
          (show (term G p ++ l).length + 5*k ≤ N by
            unfold N; rw [List.length_append]; have := term_le G p; omega))
        simpa using mul_le_mul (coeff_le G p) small (abs_nonneg _) zero_le_one
      calc
        _ ≤ ∑ _ : Choice G, (radix G:ℤ)^N :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p _ => bound p))
        _ = (G.length*9:ℤ)*(radix G:ℤ)^N := by simp [size]
        _ ≤ (radix G:ℤ)*(radix G:ℤ)^N :=
          mul_le_mul_of_nonneg_right (by unfold radix; omega) (by positivity)
        _ = _ := by rw [← pow_succ', show N+1 = l.length+5*(k+1) by unfold N; omega]
    intro x t cr
    simp only [Int.cast_sum,Int.cast_mul,Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ (α := Row V D))]
    rw [pow_succ, squares_expansion G x, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    have r := rep p x t cr
    rw [← r,← squares_expansion]
    simp [word]
    ring

end VertexDecision.RealSystem.Distance
