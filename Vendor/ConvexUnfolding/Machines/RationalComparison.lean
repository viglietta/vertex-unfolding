module

public import ConvexUnfolding.Machines.RationalNormalization
public import ConvexUnfolding.Machines.Arithmetic.RegisteredBinaryMultiply
public import ConvexUnfolding.Machines.Arithmetic.RegisteredBinarySubtract

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Registered exact comparison of nonnegative rational magnitudes. The finite
program is composed from the actual projection, copying, multiplication,
pair-output and comparison programs. All numbers remain binary. This module
does not assert a runtime for arbitrary rational geometry or acceptsPadded.
-/

@[expose] public section
namespace ConvexUnfolding.SectionE.RationalComparison

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open RegisteredPairMaps

def leftNumerator (w : Word) := firstWord (firstWord w)
def leftDenominator (w : Word) := secondWord (firstWord w)
def rightNumerator (w : Word) := firstWord (secondWord w)
def rightDenominator (w : Word) := secondWord (secondWord w)

def leftProduct (w : Word) := multiplyWord (pairWith leftNumerator rightDenominator w)
def rightProduct (w : Word) := multiplyWord (pairWith rightNumerator leftDenominator w)
def comparisonWord (w : Word) := compareWord (pairWith leftProduct rightProduct w)

theorem leftNumerator_polyTime : PolyTime leftNumerator := firstWord_polyTime.comp firstWord_polyTime
theorem leftDenominator_polyTime : PolyTime leftDenominator := secondWord_polyTime.comp firstWord_polyTime
theorem rightNumerator_polyTime : PolyTime rightNumerator := firstWord_polyTime.comp secondWord_polyTime
theorem rightDenominator_polyTime : PolyTime rightDenominator := secondWord_polyTime.comp secondWord_polyTime

theorem leftProduct_polyTime : PolyTime leftProduct :=
  multiplyWord_polyTime.comp (pairWith_polyTime leftNumerator rightDenominator
    leftNumerator_polyTime rightDenominator_polyTime)

theorem rightProduct_polyTime : PolyTime rightProduct :=
  multiplyWord_polyTime.comp (pairWith_polyTime rightNumerator leftDenominator
    rightNumerator_polyTime leftDenominator_polyTime)

theorem comparisonWord_polyTime : PolyTime comparisonWord :=
  compareWord_polyTime.comp (pairWith_polyTime leftProduct rightProduct
    leftProduct_polyTime rightProduct_polyTime)

theorem comparisonWord_spec (w : Word) :
    comparisonWord w=[decide (value (leftNumerator w)*value (rightDenominator w)<
      value (rightNumerator w)*value (leftDenominator w))] := by
  simp [comparisonWord,pairWith,compareWord,leftProduct,rightProduct,
    less_eq_decide,multiply_value]

theorem comparisonWord_pair (n d m e : Word) :
    comparisonWord (pairWords (pairWords n d) (pairWords m e))=
      [decide (value n*value e<value m*value d)] := by
  simp [comparisonWord_spec,leftNumerator,leftDenominator,rightNumerator,rightDenominator]

theorem mkRat_lt_mkRat (n d m e : Nat) (hd : 0<d) (he : 0<e) :
    mkRat (Int.ofNat n) d<mkRat (Int.ofNat m) e ↔ n*e<m*d := by
  rw [Rat.mkRat_eq_div,Rat.mkRat_eq_div]
  change ((n:Rat)/(d:Rat)<(m:Rat)/(e:Rat)) ↔ n*e<m*d
  rw [Rat.div_lt_iff (Rat.natCast_pos.mpr hd)]
  have hmul : ((m:Rat)/(e:Rat))*(d:Rat)=((m*d:Nat):Rat)/(e:Rat) := by
    simp only [Rat.div_def,Rat.natCast_mul]
    rw [Rat.mul_assoc,Rat.mul_comm (e:Rat)⁻¹ (d:Rat),←Rat.mul_assoc]
  rw [hmul,Rat.lt_div_iff (Rat.natCast_pos.mpr he),←Rat.natCast_mul,Rat.natCast_lt_natCast]

/-- Exact rational order, including unreduced fields and padded little-endian
representations, follows from positive denominator hypotheses alone. -/
theorem comparisonWord_rat (n d m e : Word) (hd : 0<value d) (he : 0<value e) :
    comparisonWord (pairWords (pairWords n d) (pairWords m e))=
      [decide (mkRat (Int.ofNat (value n)) (value d)<
        mkRat (Int.ofNat (value m)) (value e))] := by
  simp only [comparisonWord_pair,mkRat_lt_mkRat _ _ _ _ hd he]

theorem comparisonWord_length (w : Word) : (comparisonWord w).length=1 := by
  rw [comparisonWord_spec]
  rfl

theorem comparisonWord_malformed (w : Word) (h : StackPair.decodePair w=none) :
    comparisonWord w=[false] := by
  obtain ⟨hfirst,hsecond⟩ := projections_malformed w h
  have hempty : firstWord []=[] ∧ secondWord []=[] := projections_malformed [] rfl
  simp [comparisonWord_spec,leftNumerator,leftDenominator,rightNumerator,rightDenominator,
    hfirst,hsecond,hempty.1,hempty.2,value]

theorem comparisonWord_malformed_left (a b : Word) (h : StackPair.decodePair a=none) :
    comparisonWord (pairWords a b)=[false] := by
  obtain ⟨hfirst,hsecond⟩ := projections_malformed a h
  simp [comparisonWord_spec,leftNumerator,leftDenominator,rightNumerator,rightDenominator,
    hfirst,hsecond,value]

theorem comparisonWord_malformed_right (a b : Word) (h : StackPair.decodePair b=none) :
    comparisonWord (pairWords a b)=[false] := by
  obtain ⟨hfirst,hsecond⟩ := projections_malformed b h
  simp [comparisonWord_spec,leftNumerator,leftDenominator,rightNumerator,rightDenominator,
    hfirst,hsecond,value]

/-- Polynomial control of the actual intermediate products, independent of
the comparison result. This does not assume a successful geometric layout. -/
theorem product_lengths (w : Word) :
    (leftProduct w).length≤w.length*(2*w.length+1) ∧
    (rightProduct w).length≤w.length*(2*w.length+1) := by
  have houter := projections_length w
  have hleft := projections_length (firstWord w)
  have hright := projections_length (secondWord w)
  have hn : (leftNumerator w).length≤w.length := by unfold leftNumerator; omega
  have hd : (leftDenominator w).length≤w.length := by unfold leftDenominator; omega
  have hm : (rightNumerator w).length≤w.length := by unfold rightNumerator; omega
  have he : (rightDenominator w).length≤w.length := by unfold rightDenominator; omega
  have hp := multiply_length (leftNumerator w) (rightDenominator w)
  have hq := multiply_length (rightNumerator w) (leftDenominator w)
  simp only [leftProduct,rightProduct,pairWith,multiplyWord_pair]
  exact ⟨Nat.le_trans hp (Nat.mul_le_mul he (by omega)),
    Nat.le_trans hq (Nat.mul_le_mul hd (by omega))⟩

end ConvexUnfolding.SectionE.RationalComparison
