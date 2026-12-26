module

public import ConvexUnfolding.Machines.Arithmetic.BinaryWords

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Direct binary shift-and-add multiplication. The recursion is on the number
of multiplier bits, never on the represented natural-number magnitude.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryArithmetic

open Complexity Lean.Grind

def multiplyAcc (a : Word) : Word → Word → Word
  | [],acc => acc
  | b::bs,acc => multiplyAcc (false::a) bs (if b then add a acc else acc)

def multiply (a b : Word) : Word := multiplyAcc a b []

theorem multiplyAcc_value (a b acc : Word) :
    value (multiplyAcc a b acc)=value acc+value a*value b := by
  induction b generalizing a acc with
  | nil => simp [multiplyAcc,value]
  | cons b bs ih =>
    rw [multiplyAcc,ih]
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte,value,bit,add_value]
    all_goals grind

theorem multiply_value (a b : Word) : value (multiply a b)=value a*value b := by
  simpa [multiply,value] using multiplyAcc_value a b []

/-- A polynomial bound on the literal emitted representation, even when
the inputs contain redundant zero padding. -/
theorem multiplyAcc_length (a b acc : Word) :
    (multiplyAcc a b acc).length≤acc.length+b.length*(a.length+b.length+1) := by
  induction b generalizing a acc with
  | nil => simp [multiplyAcc]
  | cons b bs ih =>
    rw [multiplyAcc]
    have hh := ih (false::a) (if b then add a acc else acc)
    have ha : (if b then add a acc else acc).length≤acc.length+a.length+1 := by
      cases b
      · simp; omega
      · simpa [Nat.add_comm] using add_length a acc
    simp only [List.length_cons] at hh ⊢
    have he : bs.length*(a.length+1+bs.length+1) =
        bs.length*(a.length+(bs.length+1)+1) := by grind
    rw [he] at hh
    rw [Nat.succ_mul]
    omega

theorem multiply_length (a b : Word) :
    (multiply a b).length≤b.length*(a.length+b.length+1) := by
  simpa [multiply] using multiplyAcc_length a b []

end ConvexUnfolding.TargetRuntime.BinaryArithmetic
