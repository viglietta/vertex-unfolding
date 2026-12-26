import VertexDecision.DyadicSize

namespace VertexDecision.Dyadic

def seek (z : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0,a => (a,1)
  | n+1,a =>
    let b := a+2^n
    let p := seek z n (if b*b ≤ z then b else a)
    (p.1,p.2+n+4)

theorem seek_value (z n a : ℕ) (lo : a ≤ z.sqrt) (hi : z.sqrt < a+2^n) :
    (seek z n a).1 = z.sqrt := by
  induction n generalizing a with
  | zero =>
    rw [seek]
    simp at hi
    exact Nat.le_antisymm lo (by omega)
  | succ n ih =>
    rw [seek]
    dsimp only
    rw [pow_succ] at hi
    split
    · next e => exact ih _ (Nat.le_sqrt.mpr e) (by omega)
    next e => exact ih a lo (lt_of_not_ge (fun k => e (Nat.le_sqrt.mp k)))

theorem seek_time (z n a : ℕ) : (seek z n a).2 ≤ (n+2)^2 := by
  induction n generalizing a with
  | zero => norm_num [seek]
  | succ n ih =>
    rw [seek]
    dsimp only
    exact (Nat.add_le_add_right (Nat.add_le_add_right (ih _) _) _).trans (by nlinarith)

def sqrtTrace (n m : ℕ) (x : ℚ) : ℚ × ℕ :=
  let z := seek ⌊x*(2^m)^2⌋₊ (n+m+1) 0
  ((z.1:ℚ)/2^m,z.2+m+6)

theorem sqrt_value {x : ℚ} {n : ℕ} (h : SmallRat n (x:ℝ)) (m : ℕ) :
    (sqrtTrace n m x).1 = root m x := by
  let i := Nat.sqrt ⌊x*(2^m)^2⌋₊
  have l : (i:ℝ)/2^m ≤ Real.sqrt (x:ℝ) := by simpa [i,root] using (root_window m x).1
  have p : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have z : Real.sqrt (x:ℝ) ≤ 2^n :=
    Real.sqrt_le_iff.mpr ⟨by positivity,(le_abs_self _).trans (h.le.trans (by nlinarith))⟩
  have b : (i:ℝ) ≤ 2^(n+m) := by rw [pow_add];exact (div_le_iff₀ (by positivity)).mp (l.trans z)
  have t : i < 0+2^(n+m+1) := by
    have k : i ≤ 2^(n+m) := by exact_mod_cast b
    rw [zero_add]
    exact k.trans_lt (pow_lt_pow_right₀ (by decide) (by omega))
  simp only [sqrtTrace,seek_value _ _ _ (Nat.zero_le _) t,root]

theorem sqrt_time (n m : ℕ) (x : ℚ) : (sqrtTrace n m x).2 ≤ (n+m+5)^2 := by
  simp only [sqrtTrace]
  exact (Nat.add_le_add_right (Nat.add_le_add_right (seek_time _ _ _) _) _).trans (by nlinarith [Nat.zero_le n,Nat.zero_le m])

end VertexDecision.Dyadic
