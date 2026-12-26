import VertexDecision.KernelBound
import VertexDecision.Monomial
import VertexDecision.RootBound

noncomputable section
namespace VertexDecision.RealSystem
variable {V : Type} [Fintype V] [DecidableEq V]

def degreeBound (V : Type) [Fintype V] := 4*5^Fintype.card V

theorem more_columns : 2*Fintype.card (Row V (2*degreeBound V)) <
    Fintype.card (Degrees (degreeBound V)) := by
  unfold Row Degrees degreeBound
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun]
  simp only [Fintype.card_fin]
  nlinarith [show 0 < 5^Fintype.card V by positivity]

def coeffBound (G : List (Gate V)) : ℕ :=
  height ((degreeBound V+1)^2) ((radix G)^(degreeBound V))

theorem eliminate (G : List (Gate V)) (i : V) :
    ∃ c : Degrees (degreeBound V) → ℤ, (∃ j, c j ≠ 0) ∧
      (∀ j, |c j| ≤ (coeffBound G:ℤ)) ∧
      ∀ x t, Critical G x t → eval2 (degreeBound V) c (x i) t = 0 := by
  let D := degreeBound V
  have step (a : Degrees D) := expand_word G (2*D) (List.replicate a.1.val i) a.2.val
    (by rw [List.length_replicate]; omega)
  choose A lim repr using step
  have bound (a : Degrees D) (b : Row V (2*D)) : |A a b| ≤ ((radix G^D:ℕ):ℤ) := by
    have h := lim a b
    rw [List.length_replicate] at h
    push_cast
    exact h.trans (pow_le_pow_right₀ (by unfold radix; omega) (by omega))
  obtain ⟨c,z,m,k⟩ := short_kernel A (radix G^D) bound more_columns
  refine ⟨c,z,?_,?_⟩
  · intro a
    have size : Fintype.card (Degrees D) = (D+1)^2 := by
      simp only [Degrees,Fintype.card_prod,Fintype.card_fin,sq]
    simpa only [size,coeffBound,D] using m a
  intro x t h
  have rep (a : Degrees D) : (x i)^a.1.val * t^a.2.val =
      ∑ r, (A a r:ℝ)*basis x t r := by simpa [word] using repr a x t h
  unfold eval2
  calc
    _ = ∑ a : Degrees D, ∑ r, ((c a:ℝ)*(A a r:ℝ))*basis x t r := by
      apply Finset.sum_congr rfl
      intro a _
      rw [mul_assoc,rep,Finset.mul_sum]
      simp only [mul_assoc]
    _ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro r _
      rw [← Finset.sum_mul]
      have e : ∑ a, (c a:ℝ)*(A a r:ℝ) = 0 := by exact_mod_cast k r
      rw [e,zero_mul]

theorem critical_bound (G : List (Gate V)) (C : ℝ) (hc : 1 ≤ C)
    {x : V → ℝ} {t : ℝ} (hb : Bounded x C) (ht : C^(degreeBound V + 1) ≤ t)
    (cr : Critical G x t) :
    Bounded x (((degreeBound V:ℝ)+1)^2 * coeffBound G) := by
  intro i
  obtain ⟨c,nz,lim,e⟩ := eliminate G i
  exact eval2_sharp (degreeBound V) c (coeffBound G) C nz
    (fun p => by exact_mod_cast lim p) hc t ht (x i) (hb i) (e x t cr)

end VertexDecision.RealSystem
