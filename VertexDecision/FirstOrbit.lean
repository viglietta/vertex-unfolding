import VertexDecision.PinCompute

namespace VertexDecision.Scan

variable {R : Type} (f : R → R) (test : R → Bool)

def firstHit (x : R) : ℕ → R
  | 0 => x
  | i+1 => if test x then x else firstHit (f x) i

theorem first_eq (x : R) (n t : ℕ) (cap : n ≤ t)
    (hit : test (f^[n] x)) (fail : ∀ i < n, ¬test (f^[i] x)) :
    firstHit f test x t = f^[n] x := by
  induction t generalizing x n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero cap
    rfl
  | succ t ih =>
    rw [firstHit]
    cases n with
    | zero => exact ite_eq_left (show test x from hit)
    | succ n =>
      rw [ite_eq_right (show ¬ test x from fail 0 (by omega)),Function.iterate_succ_apply]
      exact ih (f x) n (by omega) hit (fun i e => fail (i+1) (by omega))

variable [Fintype R]

theorem before_card (x : R) (n : ℕ) (hit : test (f^[n] x))
    (fail : ∀ i < n, ¬test (f^[i] x)) : n < Fintype.card R := by
  have q (i j : Fin (n+1)) (h : i < j) (e : f^[i.val] x = f^[j.val] x) : False := by
    have eq : f^[n-j.val+i.val] x = f^[n] x := by
      rw [Function.iterate_add_apply,e,← Function.iterate_add_apply,Nat.sub_add_cancel (by omega)]
    exact fail _ (by omega : n-j.val+i.val < n) (eq.symm ▸ hit)
  have inj : Function.Injective (fun i : Fin (n+1) => f^[i.val] x) := by
    intro i j e
    rcases lt_trichotomy i j with h|h|h
    · exact (q i j h e).elim
    · exact h
    exact (q j i h e.symm).elim
  have d := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin] at d
  exact d

theorem first_correct (x : R) (n : ℕ) (hit : test (f^[n] x))
    (fail : ∀ i < n, ¬test (f^[i] x)) :
    firstHit f test x (Fintype.card R) = f^[n] x :=
  first_eq f test x n _ (before_card f test x n hit fail).le hit fail

end VertexDecision.Scan
