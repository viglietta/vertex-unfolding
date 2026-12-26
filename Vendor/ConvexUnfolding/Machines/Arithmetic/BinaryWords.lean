module

public import Complexity.StackWords
public import Complexity.Classes

/-!
# Direct binary natural-number arithmetic semantics

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Operands are arbitrary finite little-endian Boolean words. Redundant high
zero bits are allowed. No natural number is expanded into a unary word.
-/

@[expose] public section

namespace ConvexUnfolding.TargetRuntime.BinaryArithmetic

open Complexity

def bit (b : Bool) : Nat := if b then 1 else 0

/-- Numeric meaning of a little-endian bit stack. -/
def value : Word → Nat
  | [] => 0
  | b::bs => bit b+2*value bs

/-- Finite Boolean carry logic, compiled only into finite control labels. -/
def sumBit (carry a b : Bool) : Bool := (a.xor b).xor carry
def carryBit (carry a b : Bool) : Bool := (a && b) || (carry && (a || b))

theorem fullAdder (carry a b : Bool) :
    bit (sumBit carry a b)+2*bit (carryBit carry a b)=bit carry+bit a+bit b := by
  cases carry <;> cases a <;> cases b <;> decide

/-- Literal bitwise addition, matching one traversal of the operand stacks. -/
def addCarry : Bool → Word → Word → Word
  | carry,[],[] => if carry then [true] else []
  | carry,a::as,[] => sumBit carry a false :: addCarry (carryBit carry a false) as []
  | carry,[],b::bs => sumBit carry false b :: addCarry (carryBit carry false b) [] bs
  | carry,a::as,b::bs => sumBit carry a b :: addCarry (carryBit carry a b) as bs
termination_by _ a b => a.length+b.length

def add (a b : Word) : Word := addCarry false a b

/-- Correct integer addition, including carry, unequal lengths and all-zero
or empty representations. -/
theorem addCarry_value (carry : Bool) (a b : Word) :
    value (addCarry carry a b)=bit carry+value a+value b := by
  induction a generalizing carry b with
  | nil =>
    induction b generalizing carry with
    | nil => cases carry <;> simp [addCarry,value,bit]
    | cons b bs ih =>
      have hf := fullAdder carry false b
      simp only [addCarry,value,ih]
      simp only [show bit false=0 from rfl,Nat.add_zero,Nat.zero_add] at hf
      omega
  | cons a as ih =>
    cases b with
    | nil =>
      have hf := fullAdder carry a false
      simp only [addCarry,value,ih]
      simp only [show bit false=0 from rfl,Nat.add_zero,Nat.zero_add] at hf
      omega
    | cons b bs =>
      have hf := fullAdder carry a b
      simp only [addCarry,value,ih]
      omega

theorem add_value (a b : Word) : value (add a b)=value a+value b := by
  simpa [add,bit] using addCarry_value false a b

/-- The output uses at most one more bit than the total operand length. -/
theorem addCarry_length (carry : Bool) (a b : Word) :
    (addCarry carry a b).length≤a.length+b.length+1 := by
  induction a generalizing carry b with
  | nil =>
    induction b generalizing carry with
    | nil => cases carry <;> simp [addCarry]
    | cons b bs ih =>
      simp only [addCarry,List.length_cons,List.length_nil]
      have h := ih (carryBit carry false b)
      simp only [List.length_nil] at h
      omega
  | cons a as ih =>
    cases b with
    | nil =>
      simp only [addCarry,List.length_cons,List.length_nil]
      have h := ih (carryBit carry a false) []
      simp only [List.length_nil] at h
      omega
    | cons b bs =>
      simp only [addCarry,List.length_cons]
      have h := ih (carryBit carry a b) bs
      omega

theorem add_length (a b : Word) : (add a b).length≤a.length+b.length+1 :=
  addCarry_length false a b

/-- The recursive step is exactly the emitted full-adder bit followed by
the next carry on the two literal tails. -/
theorem addCarry_step (carry : Bool) (a b : Word) (h : a≠[] ∨ b≠[]) :
    addCarry carry a b = sumBit carry (a.headD false) (b.headD false) ::
      addCarry (carryBit carry (a.headD false) (b.headD false)) a.tail b.tail := by
  cases a <;> cases b <;> simp_all [addCarry]

theorem tails_decrease (a b : Word) (h : a≠[] ∨ b≠[]) :
    a.tail.length+b.tail.length<a.length+b.length := by
  cases a <;> cases b <;> simp_all
  all_goals omega

end ConvexUnfolding.TargetRuntime.BinaryArithmetic
