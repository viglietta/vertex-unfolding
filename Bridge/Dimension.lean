import Bridge.LoadScale

namespace Bridge.Dimension

private opaque depth (b n0 : Nat) :
    {k : Nat // k = max 540 (max (b.log2 + 1) n0)} := ⟨_,rfl⟩

def D (b n0 : Nat) := (depth b n0).val
theorem D_eq (b n0 : Nat) :
    D b n0 = max 540 (max (b.log2 + 1) n0) := (depth b n0).property
def N (b n0 : Nat) := 3 * D b n0
def scale (b n0 : Nat) := 2 ^ D b n0

theorem saved (b n0 : Nat) :
    2 * N b n0 + 1798 + 56760 ≤ 2 * (3 * (10000 + b.log2 + 1 + n0)) + 1798 := by
  rw [N,D_eq]
  omega

theorem ample (b n0 : Nat) :
    n0 ≤ N b n0 ∧ N b n0 < scale b n0 ∧ 2 ∣ scale b n0 := by
  unfold N scale
  refine ⟨by rw [D_eq]; omega, ?_⟩
  have large : 540 ≤ D b n0 := by rw [D_eq]; omega
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (show 2 ≤ D b n0 by omega)
  rw [eq,Nat.pow_add,show 2^2 = 4 by decide]
  exact ⟨by have := Nat.lt_two_pow_self (n := k); omega,
    ⟨2 * 2^k,by omega⟩⟩

theorem small (b n0 M A h : Nat) (pos : 0 < b) (width : scale b n0 * b = 2*h)
    (mBound : M ≤ 2*N b n0*(scale b n0*b))
    (aBound : A ≤ N b n0*(scale b n0*b)) : LoadScale.T M A h < 4^(N b n0) := by
  rw [width] at mBound aBound
  have bits : b < 2 ^ D b n0 :=
    (Nat.log2_lt (by omega)).mp (by rw [D_eq]; omega)
  obtain ⟨lo,hi⟩ := LoadScale.size M A h (D b n0) b (by rw [D_eq]; omega)
    pos bits width.symm mBound aBound
  exact Nat.lt_trans lo hi

end Bridge.Dimension
