module

public import ConvexUnfolding.Development.EncodedPathDevelopment

/-!
# Binary magnitude bounds for exact rational arithmetic

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Bounds concern the actual reduced Rat numerator and denominator. They follow
from the executable normalized-fraction formulas, not an abstract height oracle.
-/

@[expose] public section

namespace ConvexUnfolding.RationalHeight

open Lean.Grind Std

attribute [local instance] Semiring.natCast Ring.intCast

/-- Both reduced numerator magnitude and positive denominator are at most `2^B`. -/
def Height (B : Nat) (q : Rat) : Prop := q.num.natAbs≤2^B ∧ q.den≤2^B

/-- Increasing the binary exponent preserves a height bound. -/
theorem height_mono {A B : Nat} {q : Rat} (h : Height A q) (hAB : A≤B) : Height B q := by
  have hp := Nat.pow_le_pow_right (by decide : 0<2) hAB
  exact ⟨Nat.le_trans h.1 hp,Nat.le_trans h.2 hp⟩

/-- Reducing an integer fraction with positive denominator cannot increase either magnitude. -/
theorem mkRat_bound (n : Int) (d M : Nat) (hd : 0<d)
    (hn : n.natAbs≤M) (hdM : d≤M) :
    (mkRat n d).num.natAbs≤M ∧ (mkRat n d).den≤M := by
  have hnz : d≠0 := by omega
  rw [Rat.num_mkRat,Rat.den_mkRat]
  simp only [hnz,↓reduceIte]
  exact ⟨Nat.le_trans (Int.natAbs_ediv_le_natAbs n _) hn,
    Nat.le_trans (Nat.div_le_self d _) hdM⟩

/-- Multiplication adds the two binary exponents. -/
theorem height_mul {A B : Nat} {a b : Rat} (ha : Height A a) (hb : Height B b) :
    Height (A+B) (a*b) := by
  rw [Rat.mul_def']
  apply mkRat_bound _ _ _ (Nat.mul_pos a.den_pos b.den_pos)
  · rw [Int.natAbs_mul,Nat.pow_add]
    exact Nat.mul_le_mul ha.1 hb.1
  · rw [Nat.pow_add]
    exact Nat.mul_le_mul ha.2 hb.2

/-- Addition adds the two binary exponents and at most one further bit. -/
theorem height_add {A B : Nat} {a b : Rat} (ha : Height A a) (hb : Height B b) :
    Height (A+B+1) (a+b) := by
  rw [Rat.add_def']
  apply mkRat_bound _ _ _ (Nat.mul_pos a.den_pos b.den_pos)
  · calc
      (a.num*(b.den : Int)+b.num*(a.den : Int)).natAbs ≤
          (a.num*(b.den : Int)).natAbs+(b.num*(a.den : Int)).natAbs := Int.natAbs_add_le _ _
      _ = a.num.natAbs*b.den+b.num.natAbs*a.den := by simp only [Int.natAbs_mul,Int.natAbs_natCast]
      _ ≤ 2^A*2^B+2^B*2^A := Nat.add_le_add (Nat.mul_le_mul ha.1 hb.2) (Nat.mul_le_mul hb.1 ha.2)
      _ = 2^(A+B+1) := by simp [Nat.pow_add,Nat.mul_comm,Nat.two_mul]
  · have h := Nat.mul_le_mul ha.2 hb.2
    rw [←Nat.pow_add] at h
    exact Nat.le_trans h (Nat.pow_le_pow_right (by decide) (by omega))

/-- Changing a rational sign does not change numerator or denominator height. -/
theorem height_neg {A : Nat} {a : Rat} (ha : Height A a) : Height A (-a) := by
  exact ⟨by simpa [Rat.neg] using ha.1,ha.2⟩

/-- Subtraction has the same bound as addition. -/
theorem height_sub {A B : Nat} {a b : Rat} (ha : Height A a) (hb : Height B b) :
    Height (A+B+1) (a-b) := by
  rw [Rat.sub_eq_add_neg]
  exact height_add ha (height_neg hb)

/-- Inversion exchanges numerator and denominator magnitudes, also handling zero. -/
theorem height_inv {A : Nat} {a : Rat} (ha : Height A a) : Height A a⁻¹ := by
  unfold Height
  rw [Rat.num_inv,Rat.den_inv,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_sign]
  by_cases hz : a.num=0
  · simp only [hz,↓reduceIte,Nat.zero_mul]
    exact ⟨Nat.zero_le _,Nat.one_le_two_pow⟩
  · simpa only [hz,↓reduceIte,Nat.one_mul] using And.intro ha.2 ha.1

/-- Division adds binary exponents; no lower magnitude oracle is required. -/
theorem height_div {A B : Nat} {a b : Rat} (ha : Height A a) (hb : Height B b) :
    Height (A+B) (a/b) := by
  rw [Rat.div_def]
  exact height_mul ha (height_inv hb)

/-- The constants zero and one have exponent zero. -/
theorem height_zero : Height 0 (0 : Rat) := by unfold Height; decide +kernel

theorem height_one : Height 0 (1 : Rat) := by unfold Height; decide +kernel

/-- The constant two has exponent one. -/
theorem height_two : Height 1 (2 : Rat) := by unfold Height; decide +kernel

end ConvexUnfolding.RationalHeight
