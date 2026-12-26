import VertexDecision.DyadicEval

namespace VertexDecision.Dyadic.Expr
open SmallRoot

variable {n m a b d : ℕ}

theorem budget_mono (h : n ≤ a*d) (p : 1 ≤ d) (k : ℕ) : budget n k ≤ budget a k * d := by
  unfold budget PowerSpan.radius
  simp only [add_mul]
  have e (w : ℕ) : w ≤ w*d := by simpa using Nat.mul_le_mul_left w p
  have t : n+1 ≤ (a+1)*d := by rw [add_mul];omega
  repeat' first | apply Nat.add_le_add | exact e _
  all_goals
    rw [mul_right_comm (k * (a + 1)),mul_assoc k (a + 1)]
    gcongr

theorem cost_mono (e : Expr) (h : n ≤ a*d) (k : m ≤ b*d) (p : 1 ≤ d) :
    e.cost n m ≤ e.cost a b * d := by
  have succ {r s : ℕ} (v : r ≤ s*d) : r+1 ≤ (s+1)*d := by rw [add_mul];omega
  have z {r s : ℕ} (v : r ≤ s*d) (u w : ℕ) : r + budget n u + budget n w + 2 ≤
      (s + budget a u + budget a w + 2) * d := by
    simp only [add_mul]
    have := budget_mono h p u
    have := budget_mono h p w
    omega
  induction e generalizing m b with
  | atom x => exact h
  | neg x ih => exact ih k
  | add x y ih ik =>
    simp only [cost,add_mul,one_mul]
    exact Nat.add_le_add (Nat.add_le_add (ih (succ k)) (ik (succ k))) p
  | mul x y ih ik =>
    simp only [cost]
    rw [add_mul]
    exact Nat.add_le_add (ih (z k _ _)) (ik (z k _ _))
  | inv x ih => exact ih (z k x.rank x.rank)
  | sqrt x ih =>
    simp only [cost]
    rw [add_mul _ _ d,add_mul _ _ d]
    have i : (m+1)*2 ≤ (b+1)*2*d := by rw [mul_right_comm];have := succ k;omega
    exact Nat.add_le_add (Nat.add_le_add (ih i) (succ k)) (succ k)

theorem cost_linear (e : Expr) (n m : ℕ) : e.cost n m ≤ e.cost 1 1 * (n+m+1) :=
  e.cost_mono (by omega) (by omega) (by omega)

end VertexDecision.Dyadic.Expr
