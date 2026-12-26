import VertexDecision.DyadicSearch

namespace VertexDecision.Dyadic
open Flare Cap.WallLine

structure Input where
  dx : ℚ
  dy : ℚ
  drift : ℚ

structure Matches (v : Input) (C : Frame) : Prop where
  x : (v.dx:ℝ) = C.span.1
  y : (v.dy:ℝ) = C.span.2
  z : (v.drift:ℝ) = C.speed.1

def base (n : ℕ) (a : ℚ) (v : Input) : ℚ :=
  root (2*n+4) ((2*a)^2/(v.dx*v.dx + v.dy*v.dy)) + 2 * tol (2*n+4)

def delta {m : ℕ} (n : ℕ) (v : Input) (k : Fin m) (i : Fin (trials m)) : ℚ :=
  (2*k.val+1)*trial i n/v.dx

variable {n m : ℕ} {v : Input} {C : Frame} {a : ℚ}

theorem trials_size (m : ℕ) : trials m ≤ 2^(2*m+8) := by
  have p : m < 2^m := Nat.lt_two_pow_self
  have q : m*4+1 < 2^(m+3) := by rw [pow_add];omega
  unfold trials
  rw [show 2*m+8 = (m+3)+(m+3)+2 by omega,pow_add,pow_add (2:ℕ) (m+3) (m+3)]
  have r := Nat.mul_lt_mul_of_lt_of_le q q.le (by positivity)
  omega

theorem delta_bound (h : Matches v C) (x : SmallRat2 n C.span) (ne : C.span.1 ≠ 0)
    (k : Fin m) (i : Fin (trials m)) :
    SmallRat (4*n+6*m+23) (delta n v k i:ℝ) ∧ |(delta n v k i:ℝ)| ≤ (2^(2*n+4):ℝ)⁻¹ := by
  have p : 2*k.val+1 ≤ 2^(m+1) := by
    have := Nat.lt_two_pow_self (n:=m)
    rw [pow_succ]
    omega
  have q : i.val+1 ≤ 2^(2*m+8) := i.isLt.trans_le (trials_size _)
  have y := SmallRat.nat _ p
  have z := SmallRat.nat _ q
  have w : (delta n v k i:ℝ) =
      ((↑(2*k.val+1):ℝ) * (↑(i.val+1) * (2^(3*n+3*m+14):ℝ)⁻¹))/C.span.1 := by
    simp [delta,trial,h.x]
  rw [w]
  refine ⟨((y.mul (z.mul (SmallRat.power _).inv)).div x.1).mono (by omega),?_⟩
  rw [abs_div,div_le_iff₀ (abs_pos.mpr ne),abs_mul,abs_mul,
    abs_of_pos (by positivity : 0 < (2^(3*n+3*m+14):ℝ)⁻¹)]
  refine (mul_le_mul y.le (mul_le_mul_of_nonneg_right z.le (by positivity))
    (by positivity) (by positivity)).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (x.1.gap ne) (by positivity)))
  rw [← mul_assoc,← pow_add,← mul_inv,← pow_add,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    inv_mul_eq_div,le_div_iff₀ (by positivity),← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem base_bound (h : Matches v C) (x : SmallRat2 n C.span)
    (p : 0 < (a:ℝ)) (q : SmallRat n a) :
    SmallRat (12*n+17) (base n a v:ℝ) ∧
    2*(a:ℝ)/C.length + (2^(2*n+4):ℝ)⁻¹ < (base n a v:ℝ) ∧
    (base n a v:ℝ) ≤ 2*(a:ℝ)/C.length + 2*(2^(2*n+4):ℝ)⁻¹ := by
  let d := (2*a)^2/(v.dx*v.dx + v.dy*v.dy)
  have z : (d:ℝ) = (2*(a:ℝ))^2/sq2 C.span := by simp [d,h.x,h.y,sq2,dot2]
  have cost : SmallRat (6*n+3) (d:ℝ) := by
    rw [z]
    exact (((SmallRat.two.mul q).pow 2).div x.sq).mono (by omega)
  have r : Real.sqrt d = 2*(a:ℝ)/C.length := by
    rw [z,Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity)]
    rfl
  obtain ⟨l,u⟩ := root_window (2*n+4) d
  rw [r] at l u
  change SmallRat _ ((root _ d + _:ℚ):ℝ) ∧ _ < ((root _ d + _:ℚ):ℝ) ∧ ((root _ d + _:ℚ):ℝ) ≤ _
  simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,tol_cast]
  exact ⟨((root_cost cost (2*n+4)).add (SmallRat.two.mul (SmallRat.power _).inv)).mono
    (by omega),by linarith,by linarith⟩

end VertexDecision.Dyadic
