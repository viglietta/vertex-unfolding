module

public import ConvexUnfolding.Machines.Arithmetic.BinaryTrimWords
public import ConvexUnfolding.Machines.Arithmetic.EuclidClock

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Exact binary Euclid semantics. Every remainder is canonically trimmed, so
its representation is no longer than the preceding divisor representation.
The separate actual program will use the proved logarithmic Euclid clock.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryArithmetic

open Complexity

def trimmedRemainder (a d : Word) := trim (divide a d).2

theorem trimmedRemainder_value (a d : Word) :
    value (trimmedRemainder a d)=value a%value d := by
  rw [trimmedRemainder,trim_value,(divide_value a d).2]

theorem trimmedRemainder_lt (a d : Word) (h : wordZero d=false) :
    value (trimmedRemainder a d)<value d := by
  rw [trimmedRemainder_value]
  exact Nat.mod_lt _ ((wordZero_false d).mp h)

theorem trimmedRemainder_length (a d : Word) (h : wordZero d=false) :
    (trimmedRemainder a d).length≤d.length := by
  apply trim_length_of_value_lt
  rw [(divide_value a d).2]
  exact Nat.lt_trans (Nat.mod_lt _ ((wordZero_false d).mp h)) (value_lt_pow_length d)

def gcdWords (a d : Word) : Word :=
  if wordZero d=true then trim a else gcdWords d (trimmedRemainder a d)
termination_by value d
decreasing_by
  exact trimmedRemainder_lt a d (Bool.eq_false_iff.mpr (by assumption))

theorem gcdWords_value (a d : Word) : value (gcdWords a d)=Nat.gcd (value a) (value d) := by
  rw [gcdWords]
  split
  · rename_i hz
    have hd := (wordZero_correct d).mp hz
    simp [trim_value,hd]
  · rename_i hz
    rw [gcdWords_value d (trimmedRemainder a d),trimmedRemainder_value,EuclidClock.gcd_step]
termination_by value d
decreasing_by exact trimmedRemainder_lt a d (Bool.eq_false_iff.mpr (by assumption))

theorem gcdWords_canonical (a d : Word) : Canonical (gcdWords a d) := by
  rw [gcdWords]
  split
  · exact trim_canonical a
  · rename_i hz
    exact gcdWords_canonical d (trimmedRemainder a d)
termination_by value d
decreasing_by exact trimmedRemainder_lt a d (Bool.eq_false_iff.mpr (by assumption))

theorem gcdWords_length (a d : Word) (B : Nat) (ha : a.length≤B) (hd : d.length≤B) :
    (gcdWords a d).length≤B := by
  rw [gcdWords]
  split
  · exact Nat.le_trans (trim_length a) ha
  · rename_i hz
    exact gcdWords_length d (trimmedRemainder a d) B hd
      (Nat.le_trans (trimmedRemainder_length a d (Bool.eq_false_iff.mpr hz)) hd)
termination_by value d
decreasing_by exact trimmedRemainder_lt a d (Bool.eq_false_iff.mpr (by assumption))

end ConvexUnfolding.TargetRuntime.BinaryArithmetic
