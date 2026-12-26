import VertexDecision.Gradient

noncomputable section
namespace VertexDecision.RealSystem

variable {V : Type} [DecidableEq V]

theorem split_reps (l : List V) (i : V) (k : ℕ) (h : k ≤ l.count i) :
    ∃ r : List V, l.length = k+r.length ∧ ∀ x : V → ℝ, word x l = (x i)^k * word x r := by
  induction k generalizing l with
  | zero => exact ⟨l,by simp,by simp⟩
  | succ k ih =>
    have m : i ∈ l := List.count_pos_iff.mp (by omega)
    obtain ⟨r,len,e⟩ := ih (l.erase i) (by rw [List.count_erase_self]; omega)
    refine ⟨r,?_,?_⟩
    · rw [List.length_erase_of_mem m] at len
      have := List.length_pos_of_mem m
      omega
    · intro x
      have eq : word x l = x i * word x (l.erase i) := by
        simpa [word] using ((List.perm_cons_erase m).map x).prod_eq
      rw [eq,e,pow_succ]
      ring

variable [Fintype V]

theorem word_eq (x : V → ℝ) (l : List V) : word x l = ∏ i, (x i)^(l.count i) := by
  induction l with
  | nil => simp [word]
  | cons j l ih =>
    have e (i : V) : (x i)^((j::l).count i) =
        (if j = i then x i else 1) * (x i)^(l.count i) := by
      by_cases a : j = i
      · subst i; simp [pow_succ,mul_comm]
      · simp [a]
    simp_rw [e]
    rw [Finset.prod_mul_distrib]
    simp [word] at ih ⊢
    rw [ih]; exact .inl rfl

abbrev Row (V : Type) (D : ℕ) := (V → Fin 5) × Fin (D+1)
def basis {D : ℕ} (x : V → ℝ) (t : ℝ) (r : Row V D) :=
  (∏ i, (x i)^(r.1 i).val)*t^r.2.val

def Critical (G : List (Gate V)) (x : V → ℝ) (t : ℝ) :=
  ∀ i, (x i)^5 = t*(-gradient G x i)

def radix (G : List (Gate V)) : ℕ := 18*G.length+1

theorem expand_word (G : List (Gate V)) (D : ℕ) (l : List V) (j : ℕ) (h : l.length+j ≤ D) :
    ∃ c : Row V D → ℤ, (∀ r, |c r| ≤ (radix G:ℤ)^l.length) ∧
      ∀ x t, Critical G x t →
        word x l*t^j = ∑ r, (c r : ℝ)*basis x t r := by
  generalize eq : l.length = n
  induction n using Nat.strong_induction_on generalizing l j with
  | ind n ih =>
    by_cases small : ∀ i : V, l.count i < 5
    · let z : Row V D := (fun i => ⟨l.count i,small i⟩,⟨j,by omega⟩)
      refine ⟨fun r => if z=r then 1 else 0,?_,?_⟩
      · intro r
        have a : 1 ≤ (radix G:ℤ) := by unfold radix; omega
        have b := one_le_pow₀ a (n := n)
        by_cases hr : z = r <;> simp [hr]; linarith
      · intro x t _
        simp [basis,z,word_eq]
    push Not at small
    obtain ⟨i,hi⟩ := small
    obtain ⟨r,len,e⟩ := split_reps l i 5 hi
    let L (u : Choice G) := part G u ++ r
    have size (u : Choice G) : (L u).length < n := by
      unfold L
      rw [List.length_append]
      have := short_part G u
      omega
    have prev (u : Choice G) := ih _ (size u) (L u) (j+1) (by have := size u; omega) rfl
    choose c bound repr using prev
    refine ⟨fun a => ∑ u, coef G i u * c u a,?_,?_⟩
    · intro a
      have bp : (1:ℤ) ≤ radix G := by unfold radix; omega
      have lim (u : Choice G) : |c u a| ≤ (radix G:ℤ)^(n-1) :=
        (bound u a).trans (pow_le_pow_right₀ bp (by have := size u; omega))
      have cv : Fintype.card (Choice G) = G.length*9 := by
        simp [Choice,Fintype.card_prod]
      calc
        _ ≤ ∑ _ : Choice G, 2*(radix G:ℤ)^(n-1) := by
          apply (Finset.abs_sum_le_sum_abs _ _).trans
          apply Finset.sum_le_sum
          intro u _
          rw [abs_mul]
          exact mul_le_mul (small_coef _ _ _) (lim u) (abs_nonneg _) (by norm_num)
        _ = (18*(G.length:ℤ))*(radix G:ℤ)^(n-1) := by
          simp [cv]
          ring
        _ ≤ (radix G:ℤ)*(radix G:ℤ)^(n-1) :=
          mul_le_mul_of_nonneg_right (by unfold radix; omega) (by positivity)
        _ = _ := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
    · intro x t cr
      rw [e,cr i,gradient_expansion]
      simp only [Int.cast_sum,Int.cast_mul,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ (α := Row V D))]
      apply Finset.sum_congr rfl
      intro u _
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum,← repr u x t cr]
      simp [word,L,pow_succ]
      ring

end VertexDecision.RealSystem
