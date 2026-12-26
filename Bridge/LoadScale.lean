import Std

namespace Bridge.LoadScale

set_option exponentiation.threshold 600

def T (M A h : Nat) : Nat :=
  2^510 * (64*h+1) * ((M+A+1+64*h)/(64*h+1))

def J (M A h : Nat) : Nat := T M A h / (64*h+1)

def first (M A h : Nat) : Nat := T M A h - A

def last (M A h : Nat) : Nat := 2*T M A h + A - M

theorem divides (M A h : Nat) : (64*h+1) ∣ T M A h := by
  unfold T
  rw [Nat.mul_comm (2^510), Nat.mul_assoc]
  exact Nat.dvd_mul_right _ _

theorem factor (M A h : Nat) : T M A h = (64*h+1)*J M A h :=
  (Nat.mul_div_cancel' (divides M A h)).symm

theorem rounding (M A h : Nat) :
    2^510 * (M+A+1) ≤ T M A h ∧ T M A h ≤ 2^510 * (M+A+1+64*h) := by
  unfold T
  rw [Nat.mul_assoc]
  have decomp := Nat.div_add_mod (M+A+1+64*h) (64*h+1)
  have rem := Nat.mod_lt (M+A+1+64*h) (show 0 < 64*h+1 by omega)
  exact ⟨Nat.mul_le_mul_left _ (by omega), Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)⟩

theorem lower (M A h : Nat) : 2^500 * (2*h) < T M A h := by
  have one : 1 ≤ (M+A+1+64*h)/(64*h+1) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have bound := Nat.mul_le_mul_left (2^510 * (64*h+1)) one
  rw [Nat.mul_one] at bound
  exact Nat.lt_of_lt_of_le (by omega) bound

theorem large (M A h : Nat) : 2^500 ≤ T M A h := by
  have hi := (rounding M A h).1
  omega

theorem positive (M A h : Nat) : 0 < T M A h := by
  have hi := large M A h
  omega

theorem J_positive (M A h : Nat) : 0 < J M A h := by
  have pos := positive M A h
  rw [factor] at pos
  exact Nat.pos_of_mul_pos_left pos

theorem J_le (M A h : Nat) : J M A h ≤ T M A h := Nat.div_le_self _ _

theorem ends (M A h : Nat) :
    T M A h < 2*first M A h ∧ T M A h < 2*last M A h ∧
    first M A h + M + last M A h = 3*T M A h := by
  have hi := (rounding M A h).1
  unfold first last
  omega

theorem offset (M h σ U : Nat) (hu : h ≤ σ*U) :
    first M (σ*U-h) h + σ*U = T M (σ*U-h) h + h := by
  have hi := (rounding M (σ*U-h) h).1
  unfold first
  omega

theorem window (M h σ b U load : Nat) (hw : 2*h = σ*b) (hu : b ≤ U) :
    let A := σ*U-h
    (T M A h - h ≤ first M A h + load ∧ first M A h + load ≤ T M A h + h) ↔
      σ*(U-b) ≤ load ∧ load ≤ σ*U := by
  dsimp only
  have hle := Nat.mul_le_mul_left σ hu
  have top := offset M h σ U (by omega)
  rw [Nat.mul_sub]
  omega

theorem upper (M A h N : Nat) (hh : 0 < h)
    (hM : M ≤ 2*N*(2*h)) (hA : A ≤ N*(2*h)) :
    T M A h ≤ 2^510 * (3*N+34) * (2*h) := by
  apply Nat.le_trans (rounding M A h).2
  rw [Nat.mul_assoc, Nat.add_mul, Nat.mul_assoc 3]
  rw [Nat.mul_assoc 2] at hM
  exact Nat.mul_le_mul_left _ (by omega)

private theorem linear_lt_pow (D : Nat) (hd : 540 ≤ D) :
    2^510 * (3*(3*D)+34) < 2^D := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hd
  induction d with
  | zero => decide +kernel
  | succ d ih =>
    rw [← Nat.add_assoc, Nat.pow_succ]
    omega

theorem size (M A h D b : Nat) (hd : 540 ≤ D)
    (hb : 0 < b) (bits : b < 2^D) (scaled : 2*h = 2^D*b)
    (hM : M ≤ 2*(3*D)*(2*h)) (hA : A ≤ (3*D)*(2*h)) :
    T M A h < (2*h)^2 ∧ (2*h)^2 < 4^(3*D) := by
  have hpow := Nat.pow_pos (n := D) (show 0 < 2 by decide)
  have pos := Nat.mul_pos hpow hb
  have hh : 0 < h := by omega
  have hi := upper M A h (3*D) hh hM hA
  have small : 2^510 * (3*(3*D)+34) < 2*h := by
    have b1 := Nat.mul_le_mul_left (2^D) hb
    rw [Nat.mul_one] at b1
    have := linear_lt_pow D hd
    omega
  refine ⟨Nat.lt_of_le_of_lt hi ?_, ?_⟩
  · rw [Nat.pow_two]
    exact Nat.mul_lt_mul_of_pos_right small (by omega)
  · have largeB : 2*h < 2^D * 2^D := by
      rw [scaled]
      exact Nat.mul_lt_mul_of_pos_left bits hpow
    calc
      (2*h)^2 < (2^D * 2^D)^2 := Nat.pow_lt_pow_left largeB (by decide)
      _ = 2^((D+D)*2) := by rw [Nat.pow_mul, Nat.pow_add]
      _ < 2^(2*(3*D)) := Nat.pow_lt_pow_right (by decide) (by omega)
      _ = 4^(3*D) := by rw [Nat.pow_mul]

def precision (b N₀ : Nat) : Nat := 10000 + (b.log2 + 1) + N₀

theorem half_width (D b : Nat) (hd : 1 ≤ D) : 2*(2^D*b/2) = 2^D*b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.pow_add, Nat.pow_one, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]

theorem calibrated (b N₀ M U : Nat) (hb : 0 < b)
    (hM : M ≤ 2*(3*precision b N₀)*(2^precision b N₀*b))
    (hU : U ≤ 3*precision b N₀*b) :
    let D := precision b N₀
    let B := 2^D*b
    let h := B/2
    let A := 2^D*U-h
    N₀ ≤ 3*D ∧ 3*D < 2^D ∧ 2*h = B ∧ T M A h < B^2 ∧ B^2 < 4^(3*D) := by
  intro D B h A
  have d : 540 ≤ D := by unfold D precision; omega
  have bits : b < 2^D := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by unfold D precision; omega))
  have split : 2*h = B := half_width D b (by omega)
  have a : A ≤ 3*D*B := by
    have hi := Nat.mul_le_mul_left (2^D) hU
    change 2^D * U ≤ 2^D * (3 * D * b) at hi
    rw [← Nat.mul_assoc, Nat.mul_comm (2^D) (3*D), Nat.mul_assoc] at hi
    exact Nat.le_trans (Nat.sub_le _ _) hi
  have limits := size M A h D b d hb bits split (by rw [split]; exact hM)
    (by rw [split]; exact a)
  rw [split] at limits
  refine ⟨by unfold D precision; omega, ?_, split, limits⟩
  have := linear_lt_pow D d
  omega

theorem deviation (M A h : Nat) (ν : Rat) (hν : 0 ≤ ν) :
    (h:Rat)*(ν/(T M A h:Rat)) ≤ ν/(2:Rat)^500 := by
  have hr : (2:Rat)^500*(h:Rat) ≤ (T M A h:Rat) := by
    have hn : 2^500*h ≤ T M A h := by have := lower M A h; omega
    exact_mod_cast hn
  have hc := Rat.mul_le_mul_of_nonneg_right hr hν
  have ht : (0:Rat) < T M A h := Rat.natCast_pos.mpr (positive M A h)
  have hp : (0:Rat) < 2^500 := Rat.pow_pos (by decide)
  apply Rat.le_of_mul_le_mul_right _ ht
  apply Rat.le_of_mul_le_mul_right _ hp
  rw [Rat.mul_assoc (h:Rat), Rat.div_mul_cancel (Rat.ne_of_gt ht),
      Rat.mul_assoc (ν / (2:Rat)^500), Rat.mul_comm (T M A h:Rat) ((2:Rat)^500),
      ← Rat.mul_assoc (ν / (2:Rat)^500), Rat.div_mul_cancel (Rat.ne_of_gt hp)]
  grind

theorem theta (M A h : Nat) (ν : Rat) :
    (h:Rat)*(ν/(T M A h:Rat)) + (ν/(T M A h:Rat))/64 = ν/(64*(J M A h:Rat)) := by
  have ht : (0:Rat) < T M A h := Rat.natCast_pos.mpr (positive M A h)
  have hj : (0:Rat) < J M A h := Rat.natCast_pos.mpr (J_positive M A h)
  have hf : (T M A h:Rat) = (64*(h:Rat)+1)*(J M A h:Rat) := by
    exact_mod_cast factor M A h
  have h64 : (0:Rat) < 64 := by decide
  have hi := Rat.mul_inv_cancel _ (Rat.ne_of_gt ht)
  have h1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hj)
  have h2 := Rat.mul_inv_cancel _ (Rat.ne_of_gt h64)
  simp only [Rat.div_def, Rat.inv_mul_rev]
  grind

end Bridge.LoadScale
