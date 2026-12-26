import VertexDecision.DistanceExact

noncomputable section
namespace VertexDecision.RealSystem.Distance

variable {V : Type} {w : V → ℝ}

def accuracy (h : ℕ) : ℝ := (1/2:ℝ)^(2^h:ℕ)

theorem accuracy_pos (h : ℕ) : 0 < accuracy h := by unfold accuracy; positivity

theorem accuracy_le (h : ℕ) : ((h:ℝ)+1)*accuracy h ≤ 1 := by
  rw [accuracy,one_div,inv_pow,← div_eq_mul_inv,div_le_one (by positivity)]
  have b : h+1 ≤ 2^(2^h:ℕ) :=
    le_trans (show h+1 ≤ 2^h from Nat.lt_two_pow_self)
      (Nat.pow_le_pow_right (by decide) (Nat.lt_two_pow_self (n:=h)).le)
  exact_mod_cast b

theorem accuracy_anti {i j : ℕ} (le : i ≤ j) : accuracy j ≤ accuracy i :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.pow_le_pow_right (by decide) le)

theorem sum_small {h : ℕ} (xs : List (Gate V))
    (near : ∀ i ∈ xs, |residual i w| ≤ accuracy h) :
    sumSquares xs w ≤ xs.length * (accuracy h)^2 := by
  induction xs with
  | nil => simp [sumSquares]
  | cons i xs ih =>
    have now := near i List.mem_cons_self
    have rh := ih (fun j hj => near j (List.mem_cons_of_mem _ hj))
    have v := (sq_le_sq₀ (abs_nonneg _) (accuracy_pos h).le).mpr now
    rw [sq_abs] at v
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    change (residual i w)^2+sumSquares xs w ≤ _
    linarith only [v,rh]

theorem strict_error {h : ℕ} (xs : List (Gate V)) (le : xs.length ≤ h)
    (near : ∀ i ∈ xs, |residual i w| ≤ accuracy h) :
    sumSquares xs w < accuracy h := by
  have bound : (xs.length:ℝ) < h+1 := by exact_mod_cast (show xs.length < h+1 by omega)
  have lt := (mul_lt_mul_of_pos_right bound (accuracy_pos h)).trans_le (accuracy_le h)
  apply lt_of_le_of_lt (sum_small xs near)
  rw [sq,← mul_assoc]
  exact mul_lt_of_lt_one_left (accuracy_pos _) lt

variable [Fintype V]

set_option maxHeartbeats 600000 in
theorem restore {G : List (Gate V)} {h k : ℕ} (xs : List (Gate V))
    (size : stages (Fintype.card V) (G.length + xs.length) k ≤ h)
    (bound : ∀ i, (w i)^2 ≤ 2^k) (sol : Solves G w)
    (near : ∀ i ∈ xs, |residual i w| ≤ accuracy h) :
    ∃ y, Solves G y ∧ (Solves xs y) ∧ ∀ i, (y i)^2 ≤ 2^k := by
  have len : xs.length ≤ h := by unfold stages at size; omega
  have err := (strict_error xs len near).trans_le (accuracy_anti size)
  let H := G ++ xs
  have cond : sumSquares H w < accuracy (stages (Fintype.card V) H.length k) := by
    unfold H
    rw [split_error,squares_zero.mpr sol,zero_add,List.length_append]
    exact err
  obtain ⟨y,result,by'⟩ := near_implies_exact (G:=H) bound cond
  obtain ⟨u,v⟩ := (join_iff G xs y).mp result
  exact ⟨y,u,v,by'⟩

end VertexDecision.RealSystem.Distance
