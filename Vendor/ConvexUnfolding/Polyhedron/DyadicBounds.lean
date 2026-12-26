module

public import ConvexUnfolding.Polyhedron.CircuitBounds
public import ConvexUnfolding.Polyhedron.FiniteSchedule

/-!
# Exact exponent arithmetic and rational numerator/denominator bounds

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

These are the actual integer-exponent functions in the reference program.
No magnitude or reciprocal lower bound is supplied as a certificate assumption.
-/

@[expose] public section
namespace ConvexUnfolding.SectionC.DyadicBounds
open Lean.Grind ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength)

def power (k : Nat) : Rat := (2:Rat)^k

def radius (k : Nat) : Rat := 1/power k

theorem power_pos (k : Nat) : 0<power k := Rat.pow_pos (by decide)
theorem power_nonneg (k : Nat) : 0≤power k := Rat.le_of_lt (power_pos k)
theorem power_ne_zero (k : Nat) : power k≠0 := by have := power_pos k; grind

theorem power_zero : power 0=1 := rfl

theorem power_succ (k : Nat) : power (k+1)=power k*2 := Rat.pow_succ 2 k

theorem power_add (a b : Nat) : power (a+b)=power a*power b := by
  exact Semiring.pow_add 2 a b

theorem power_one_le (k : Nat) : 1≤power k := by
  induction k with
  | zero => exact Rat.le_refl
  | succ n ih => rw [power_succ]; grind

theorem power_mono (a b : Nat) (h : a≤b) : power a≤power b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [power_add]
  have hp := Rat.mul_nonneg (power_nonneg a) (show 0≤power d-1 by have := power_one_le d; grind)
  grind

theorem radius_pos (k : Nat) : 0<radius k := inverse_positive _ (power_pos k)
theorem radius_nonneg (k : Nat) : 0≤radius k := Rat.le_of_lt (radius_pos k)
theorem radius_zero : radius 0=1 := by unfold radius; rw [power_zero]; grind

theorem radius_mono (a b : Nat) (h : a≤b) : radius b≤radius a := by
  exact (positive_inverse_bound (power b) (power a) (power_pos a) (power_mono a b h)).2

theorem radius_le_one (a : Nat) : radius a≤1 := by
  have h := radius_mono 0 a (Nat.zero_le _)
  rwa [radius_zero] at h

theorem radius_power (k : Nat) : radius k*power k=1 := by
  unfold radius
  grind [power_ne_zero]

theorem power_radius (k : Nat) : power k*radius k=1 := by
  have := radius_power k
  grind

theorem radius_successor (k : Nat) : radius (k+1)=radius k/2 := by
  unfold radius
  rw [power_succ]
  grind

/-- Exact one- and two-factor exponents; None means a zero bound. -/
def val : Option Nat → Rat
  | none => 0
  | some k => power k

def eprod (a b : Option Nat) : Option Nat := do return (← a)+(← b)

def esum (a b : Option Nat) : Option Nat :=
  match a,b with
  | none,b => b
  | a,none => a
  | some a,some b => some (max a b+1)

/-- Actual three-input esum: the positive-entry count determines the loss. -/
def esum3 (a b c : Option Nat) : Option Nat :=
  match a,b,c with
  | none,b,c => esum b c
  | a,none,c => esum a c
  | a,b,none => esum a b
  | some a,some b,some c => some (max a (max b c)+2)

theorem val_nonneg (a : Option Nat) : 0≤val a := by
  cases a with
  | none => exact Rat.le_refl
  | some k => exact power_nonneg k

theorem val_eprod (a b : Option Nat) : val (eprod a b)=val a*val b := by
  cases a <;> cases b <;> simp [eprod,val,power_add]

theorem val_esum (a b : Option Nat) : val a+val b≤val (esum a b) := by
  cases a with
  | none => simp [val,esum,Rat.zero_add,Rat.add_zero]
  | some a =>
    cases b with
    | none => simp [val,esum,Rat.zero_add,Rat.add_zero]
    | some b =>
      simp only [val,esum]
      rw [power_succ]
      have ha := power_mono a (max a b) (Nat.le_max_left _ _)
      have hb := power_mono b (max a b) (Nat.le_max_right _ _)
      grind

theorem val_esum3 (a b c : Option Nat) : val a+val b+val c≤val (esum3 a b c) := by
  cases a with
  | none => simpa [esum3,val,Rat.zero_add,Rat.add_zero] using val_esum b c
  | some a =>
    cases b with
    | none => simpa [esum3,val,Rat.zero_add,Rat.add_zero] using val_esum (some a) c
    | some b =>
      cases c with
      | none => simpa [esum3,val,Rat.zero_add,Rat.add_zero] using val_esum (some a) (some b)
      | some c =>
        simp only [val,esum3]
        rw [show max a (max b c)+2=(max a (max b c)+1)+1 by omega]
        rw [power_succ,power_succ]
        have ha := power_mono a (max a (max b c)) (by omega)
        have hb := power_mono b (max a (max b c)) (by omega)
        have hc := power_mono c (max a (max b c)) (by omega)
        have hp := power_nonneg (max a (max b c))
        grind

/-- The original magnitude_exponent with Nat subtraction implementing max(0,...). -/
def magnitudeExponent (q : Rat) : Option Nat :=
  if q=0 then none else some (bitLength q.num.natAbs+1-bitLength q.den)

def reciprocalExponent (q : Rat) : Nat := bitLength q.den+1-bitLength q.num.natAbs

theorem bitLength_positive (n : Nat) (hn : n≠0) : bitLength n=n.log2+1 := by
  simp [bitLength,hn]

theorem bitLength_upper (n : Nat) : n≤2^(bitLength n) := by
  by_cases hn : n=0
  · subst n; decide
  · rw [bitLength_positive n hn]
    exact Nat.le_of_lt Nat.lt_log2_self

theorem bitLength_lower (n : Nat) (hn : n≠0) : 2^(bitLength n-1)≤n := by
  rw [bitLength_positive n hn]
  simpa using Nat.log2_self_le hn

/-- Numerator magnitude times the denominator's binary normalization. -/
theorem integer_ratio_upper (n d : Nat) (hd : d≠0) :
    n≤2^(bitLength n+1-bitLength d)*d := by
  have hu := bitLength_upper n
  have hl := bitLength_lower d hd
  have hdpos : 0<bitLength d := by rw [bitLength_positive d hd]; omega
  have hexp : bitLength n≤(bitLength n+1-bitLength d)+(bitLength d-1) := by omega
  have hp := Nat.pow_le_pow_right (by decide : 1≤2) hexp
  rw [Nat.pow_add] at hp
  have hmul := Nat.mul_le_mul_left (2^(bitLength n+1-bitLength d)) hl
  omega

/-- The actual bit-length formula bounds every rational constant. -/
theorem magnitude_bound (q : Rat) : Bounded q (val (magnitudeExponent q)) := by
  by_cases hq : q=0
  · subst q
    simp [magnitudeExponent,val,Bounded]
  · simp only [magnitudeExponent,hq,↓reduceIte,val]
    have hn : q.num.natAbs≤2^(bitLength q.num.natAbs+1-bitLength q.den)*q.den :=
      integer_ratio_upper q.num.natAbs q.den q.den_nz
    have hnum := Int.le_natAbs (a:=q.num)
    have hneg := Int.le_natAbs (a:= -q.num)
    have hicast : (q.num.natAbs:Int)≤((2^(bitLength q.num.natAbs+1-bitLength q.den)*q.den:Nat):Int) := by omega
    simp only [Int.natAbs_neg] at hneg
    unfold Bounded power
    constructor
    · rw [Rat.le_iff]
      simp only [Rat.neg_num,Rat.neg_den,Rat.num_pow,Rat.den_pow]
      change -((2:Int)^(bitLength q.num.natAbs+1-bitLength q.den))*q.den≤q.num*(1:Nat)^(bitLength q.num.natAbs+1-bitLength q.den)
      rw [Int.natCast_mul,Int.natCast_pow] at hicast
      simp only [Int.one_pow,Int.mul_one,Int.cast_ofNat_Int,Int.neg_mul] at *
      omega
    · rw [Rat.le_iff]
      simp only [Rat.num_pow,Rat.den_pow]
      change q.num*(1:Nat)^(bitLength q.num.natAbs+1-bitLength q.den)≤((2:Int)^(bitLength q.num.natAbs+1-bitLength q.den))*q.den
      rw [Int.natCast_mul,Int.natCast_pow] at hicast
      simp only [Int.one_pow,Int.mul_one,Int.cast_ofNat_Int,Int.neg_mul] at *
      omega

/-- The inverse's magnitude exponent is exactly reciprocal_exponent(q). -/
theorem inverse_magnitude_exponent (q : Rat) (hq : q≠0) :
    magnitudeExponent (1/q)=some (reciprocalExponent q) := by
  have hn : q.num≠0 := by intro h; exact hq (Rat.num_eq_zero.mp h)
  have hi : q⁻¹≠0 := by grind
  unfold magnitudeExponent reciprocalExponent
  simp only [Rat.div_def,Rat.one_mul,hi,↓reduceIte,Rat.num_inv,Rat.den_inv,hn,
    ↓reduceIte,Int.natAbs_mul,Int.natAbs_sign_of_ne_zero hn,Int.natAbs_natCast,Nat.one_mul]

/-- No unproved lower-bound input: it follows from the original bit lengths. -/
theorem reciprocal_lower_bound (q : Rat) (hq : q≠0) :
    radius (reciprocalExponent q)≤q ∨ q≤ -radius (reciprocalExponent q) := by
  have hb := magnitude_bound (1/q)
  rw [inverse_magnitude_exponent q hq] at hb
  change -power (reciprocalExponent q)≤1/q ∧ 1/q≤power (reciprocalExponent q) at hb
  have hp := power_pos (reciprocalExponent q)
  have hr := radius_pos (reciprocalExponent q)
  have hm := radius_power (reciprocalExponent q)
  by_cases hpos : 0<q
  · left
    have hprod := Rat.mul_nonneg (show 0≤power (reciprocalExponent q)-1/q by grind)
      (Rat.mul_nonneg (show 0≤q by grind) (show 0≤radius (reciprocalExponent q) by grind))
    have he : (power (reciprocalExponent q)-1/q)*(q*radius (reciprocalExponent q))=q-radius (reciprocalExponent q) := by grind
    rw [he] at hprod
    grind
  · right
    have hprod := Rat.mul_nonneg (show 0≤power (reciprocalExponent q)+1/q by grind)
      (Rat.mul_nonneg (show 0≤ -q by grind) (show 0≤radius (reciprocalExponent q) by grind))
    have he : (power (reciprocalExponent q)+1/q)*(-q*radius (reciprocalExponent q))= -q-radius (reciprocalExponent q) := by grind
    rw [he] at hprod
    grind

/-- The precise h+d+2 domain shrink supplies the quarter-baseline reserve. -/
theorem quarter_domain (h d k : Nat) (hk : h+d+2≤k) (u : Rat)
    (hu : 0≤u) (huk : u≤radius k) : u*power d≤radius h/4 := by
  have hm := radius_mono (h+d+2) k hk
  have hpow : power (h+d+2)=4*(power h*power d) := by
    rw [power_add,power_add]
    change (power h*power d)*4=4*(power h*power d)
    grind
  have hp := power_pos d
  have hrule : radius (h+d+2)*power d=radius h/4 := by
    unfold radius
    rw [hpow]
    have hh0 := power_ne_zero h
    have hd0 := power_ne_zero d
    grind
  have hmul := Rat.mul_le_mul_of_nonneg_right (show u≤radius (h+d+2) by grind) (power_nonneg d)
  rwa [hrule] at hmul

end ConvexUnfolding.SectionC.DyadicBounds
