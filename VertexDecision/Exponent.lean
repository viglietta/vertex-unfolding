import VertexDecision.RootBound

namespace VertexDecision.RealSystem

def budget (n m : ℕ) := 3*n + m + 7

private theorem height_nat (n m : ℕ) :
    let D : ℕ := 4*5^n
    let B : ℕ := (18*m+1)^D
    let H : ℕ := 2*((D+1)^2)*B+2
    (D+1)^2 * H ≤ 2^(2^budget n m) := by
  let D := 4*5^n
  let A := (D+1)^2
  let B := (18*m+1)^D
  have dp : 0 < D := by unfold D; positivity
  have aux : 0 < A*B := by unfold A B; positivity
  have ha : A ≤ 2^(2*D) := by
    rw [mul_comm 2 D,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := D)) 2
  have hb : B ≤ 2^(18*m*D) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := 18*m)) D
  have hd : D ≤ 2^(3*n+2) := by
    rw [pow_add,pow_mul,mul_comm]
    exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by decide : 5 ≤ 2^3) n)
  have hm : 6+18*m ≤ 2^(m+5) := by
    have hm := Nat.lt_two_pow_self (n := m)
    rw [pow_add]
    omega
  have expBound : 2+2*D*2+18*m*D ≤ 2^(budget n m) := by
    calc
      _ ≤ (6+18*m)*D := by rw [add_mul]; omega
      _ ≤ 2^(m+5) * 2^(3*n+2) := Nat.mul_le_mul hm hd
      _ = _ := by rw [← pow_add,show m+5+(3*n+2) = budget n m by unfold budget; omega]
  change A*(2*A*B+2) ≤ _
  calc
    _ ≤ A*(4*(A*B)) := Nat.mul_le_mul_left _ (by rw [mul_assoc]; omega)
    _ = 2^2*A^2*B := by ring
    _ ≤ 2^2*(2^(2*D))^2*2^(18*m*D) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha 2)) hb
    _ = 2^(2+2*D*2+18*m*D) := by rw [← pow_mul,← pow_add,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) expBound

theorem height_bound (n m : ℕ) :
    let D : ℕ := 4*5^n
    let B : ℕ := (18*m+1)^D
    let H : ℕ := 2*((D+1)^2)*B+2
    ((D:ℝ)+1)^2 * (H:ℝ) ≤ (2:ℝ)^(2^budget n m) := by
  dsimp only
  exact_mod_cast height_nat n m

end VertexDecision.RealSystem
