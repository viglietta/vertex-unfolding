import VertexDecision.RayClock
import VertexDecision.TrialBits

namespace VertexDecision.Dyadic
open DiskSection.Alg

variable {x : ℚ} {n m : ℕ}

def width (x : ℚ) := (Q.read x).peak

theorem widen {i a b : ℕ} (h : i ≤ 2^a) (s : a ≤ b) : i ≤ 2^b :=
  h.trans (Nat.pow_le_pow_right (by decide) s)

theorem width_le (h : SmallRat n (x:ℝ)) : width x ≤ 2^n := by
  obtain ⟨l,r⟩ := canon_bound (r:=x) h
  change |x.num| ≤ _ at l
  rw [← Int.natCast_natAbs] at l
  exact max_le (Nat.zero_le _) (max_le (by exact_mod_cast l) r)

theorem natural_le (h : SmallRat n (x:ℝ)) : ⌊x⌋₊ ≤ 2^n := by
  apply Nat.floor_le_of_le
  exact_mod_cast (show (x:ℝ) ≤ 2^n from (le_abs_self _).trans h.le)

theorem signed_le (h : SmallRat n (x:ℝ)) : ⌊x⌋.natAbs ≤ 2^n := by
  have a : |x| ≤ (2:ℚ)^n := by exact_mod_cast h.le
  have z : |⌊x⌋| ≤ (2:ℤ)^n := by
    rw [abs_le]
    exact ⟨Int.le_floor.mpr (by exact_mod_cast (abs_le.mp a).1),
      by exact_mod_cast (Int.floor_le x).trans (abs_le.mp a).2⟩
  rw [← Int.natCast_natAbs] at z
  exact_mod_cast z

def seekPeak (z : ℕ) : ℕ → ℕ → ℕ
  | 0,a => a
  | t+1,a =>
    let b := a+2^t
    max (b*b) (seekPeak z t (if b*b ≤ z then b else a))

theorem seekPeak_le (z t a : ℕ) : seekPeak z t a ≤ (a+2^t)^2 := by
  induction t generalizing a with
  | zero =>
    rw [seekPeak]
    norm_num
    nlinarith
  | succ t ih =>
    rw [seekPeak,pow_succ]
    dsimp only
    have ht := Nat.zero_le ((2:ℕ)^t)
    refine max_le ?_ ((ih _).trans ?_)
    · rw [← sq]
      exact Nat.pow_le_pow_left (by omega) _
    exact Nat.pow_le_pow_left (by split <;> omega) _

def sqrtPeak (n m : ℕ) (x : ℚ) :=
  let d := x*(2^m)^2
  max (width d) (max ⌊d⌋₊ (max (seekPeak ⌊d⌋₊ (n+m+1) 0) (width (sqrtTrace n m x).1)))

theorem sqrtPeak_le (h : SmallRat n (x:ℝ)) (m : ℕ) :
    sqrtPeak n m x ≤ 2^(2*(n+m+1)) := by
  have p : SmallRat (n+m*2) ((x*(2^m)^2:ℚ):ℝ) := by
    rw [Rat.cast_mul,Rat.cast_pow,Rat.cast_pow,Rat.cast_ofNat]
    exact h.mul ((SmallRat.power m).pow 2)
  simp only [sqrtPeak,sqrt_value h]
  refine max_le (widen (width_le p) (by omega)) (max_le (widen (natural_le p) (by omega))
    (max_le ((seekPeak_le _ _ _).trans ?_) (widen (width_le (root_cost h m)) (by omega))))
  rw [zero_add,← pow_mul,mul_comm]

end VertexDecision.Dyadic
