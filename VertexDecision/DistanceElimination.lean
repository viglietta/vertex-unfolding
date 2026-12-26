import VertexDecision.DistanceExpansion

noncomputable section
namespace VertexDecision.RealSystem.Distance

variable {V : Type} [Fintype V] [DecidableEq V]

def degree (V : Type) [Fintype V] : ℕ := 20*5^Fintype.card V

theorem columns : 2*Fintype.card (Row V (5*degree V)) < Fintype.card (Degrees (degree V)) := by
  unfold Row Degrees degree
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun]
  simp only [Fintype.card_fin]
  nlinarith [show 0 < 5^Fintype.card V by positivity]

def cost (G : List (Gate V)) :=
  height ((degree V+1)^2) (radix G ^ (5*degree V))

theorem inv_annihilator (G : List (Gate V)) :
    ∃ c : Degrees (degree V) → ℤ, (∃ j, c j ≠ 0) ∧
      (∀ j, |c j| ≤ (cost G:ℤ)) ∧
      ∀ x t, Critical G x t → 0 < sumSquares G x →
        eval2 (degree V) c (sumSquares G x)⁻¹ t = 0 := by
  let D := degree V
  have step (a : Degrees D) := expand G (5*D) a.2.val (D-a.1.val) []
    (by rw [List.length_nil]; omega)
  choose A lim repr using step
  have bound (a : Degrees D) (b : Row V (5*D)) : |A a b| ≤ ((radix G^(5*D):ℕ):ℤ) := by
    have h := lim a b
    rw [List.length_nil] at h
    push_cast
    exact h.trans (pow_le_pow_right₀ (by unfold radix; omega) (by omega))
  obtain ⟨c,z,m,k⟩ := short_kernel A (radix G^(5*D)) bound columns
  refine ⟨c,z,?_,?_⟩
  · intro a
    have size : Fintype.card (Degrees D) = (D+1)^2 := by
      simp only [Degrees,Fintype.card_prod,Fintype.card_fin,sq]
    simpa only [size,cost,D] using m a
  intro x t h pos
  have rep (a : Degrees D) :
      (sumSquares G x) ^ D * (sumSquares G x)⁻¹ ^ a.1.val * t^a.2.val =
      ∑ r, (A a r:ℝ)*basis x t r := by
    rw [inv_pow,← pow_sub₀ _ pos.ne' (show a.1.val ≤ D by omega)]
    simpa [word] using repr a x t h
  apply (mul_eq_zero.mp (show (sumSquares G x)^D * eval2 (degree V) c (sumSquares G x)⁻¹ t = 0 from ?_)).resolve_left
    (pow_ne_zero _ pos.ne')
  unfold eval2
  rw [Finset.mul_sum]
  calc
    _ = ∑ a : Degrees D, ∑ r, ((c a:ℝ)*(A a r:ℝ))*basis x t r := by
      apply Finset.sum_congr rfl
      intro a _
      rw [show (sumSquares G x)^D * ((c a:ℝ) * (sumSquares G x)⁻¹ ^ a.1.val * t^a.2.val) =
        (c a:ℝ) * ((sumSquares G x)^D * (sumSquares G x)⁻¹ ^ a.1.val * t^a.2.val) by ring,
        rep,Finset.mul_sum]
      simp only [mul_assoc]
    _ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro r _
      rw [← Finset.sum_mul]
      have e : ∑ a, (c a:ℝ)*(A a r:ℝ) = 0 := by exact_mod_cast k r
      rw [e,zero_mul]

omit [DecidableEq V] in
theorem cost_bound (G : List (Gate V)) :
    ((degree V:ℝ)+1)^2 * (cost G:ℝ) ≤
      (2:ℝ)^(2^budget (Fintype.card V+2) G.length) := by
  apply le_trans _ (height_bound (Fintype.card V+2) G.length)
  have e : 4*5^(Fintype.card V+2) = 5*degree V := by
    rw [pow_add,degree]; ring
  rw [e]
  norm_cast
  unfold cost height radix
  have h : (degree V+1)^2 ≤ (5*degree V+1)^2 :=
    Nat.pow_le_pow_left (by omega) _
  exact Nat.mul_le_mul h (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)) _)

end VertexDecision.RealSystem.Distance
