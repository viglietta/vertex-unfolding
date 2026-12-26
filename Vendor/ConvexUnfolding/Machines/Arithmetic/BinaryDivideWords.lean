module

public import ConvexUnfolding.Machines.Arithmetic.BinarySubtractWords
public import ConvexUnfolding.Input.BinaryTargetParser

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Bit-scanned long-division semantics. Each dividend bit causes at most one
binary comparison/subtraction. Division by zero follows Nat.div/Nat.mod:
zero quotient and the unchanged dividend remainder.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryArithmetic

open Complexity Lean.Grind

theorem value_append (a b : Word) : value (a++b)=value a+2^a.length*value b := by
  induction a with
  | nil => simp [value]
  | cons x xs ih =>
    simp only [List.cons_append,value,List.length_cons,Nat.pow_succ,ih]
    grind

/-- The existing target parser's most-significant-first bit evaluator is
the same integer as the reversed internal little-endian representation. -/
theorem evalBits_value (n : Nat) (bits : Word) :
    BinaryTarget.evalBits n bits=2^bits.length*n+value bits.reverse := by
  induction bits generalizing n with
  | nil => simp [BinaryTarget.evalBits,value]
  | cons b bs ih =>
    rw [BinaryTarget.evalBits,ih]
    change 2^bs.length*(2*n+bit b)+value bs.reverse = _
    simp only [List.length_cons,List.reverse_cons,value_append,List.length_reverse,
      value,Nat.pow_succ]
    grind

theorem evalBits_reverse (a : Word) : BinaryTarget.evalBits 0 a.reverse=value a := by
  simp [evalBits_value]

def wordZero (d : Word) : Bool := !(less [] d)

theorem wordZero_correct (d : Word) : wordZero d=true ↔ value d=0 := by
  simp [wordZero,less_false_iff,value]

theorem wordZero_false (d : Word) : wordZero d=false ↔ 0<value d := by
  simp [wordZero,less_correct,value]

/-- One comparison and at most one subtraction, returning a quotient bit
and the corresponding remainder. -/
def reduceRemainder (r d : Word) : Bool × Word :=
  if less r d then (false,r) else (true,difference r d)

theorem reduceRemainder_value (r d : Word) (h : value r<2*value d) :
    value r=bit (reduceRemainder r d).1*value d+value (reduceRemainder r d).2 ∧
      value (reduceRemainder r d).2<value d := by
  cases hl : less r d
  · have hle := (less_false_iff r d).mp hl
    have he := difference_value_of_le r d hle
    simp only [reduceRemainder,hl,Bool.false_eq_true,↓reduceIte,bit,Nat.one_mul]
    exact ⟨he,by omega⟩
  · have hlt := (less_correct r d).mp hl
    simp only [reduceRemainder,hl,↓reduceIte,bit,Bool.false_eq_true,Nat.zero_mul,Nat.zero_add]
    exact ⟨trivial,hlt⟩

theorem reduceRemainder_length (r d : Word) :
    (reduceRemainder r d).2.length≤max r.length d.length := by
  unfold reduceRemainder
  split
  · simp; omega
  · simp [difference_length]

def divisionStep (d : Word) (b : Bool) (q r : Word) : Word × Word :=
  let next := reduceRemainder (b::r) d
  (next.1::q,next.2)

theorem divisionStep_value (d : Word) (b : Bool) (q r : Word) (hr : value r<value d) :
    value (divisionStep d b q r).1*value d+value (divisionStep d b q r).2 =
      2*(value q*value d+value r)+bit b ∧
    value (divisionStep d b q r).2<value d := by
  have hb : bit b≤1 := by cases b <;> decide
  have hsmall : value (b::r)<2*value d := by simp only [value]; omega
  have hred := reduceRemainder_value (b::r) d hsmall
  refine ⟨?_,hred.2⟩
  simp only [divisionStep,value] at *
  grind

theorem divisionStep_lengths (d : Word) (b : Bool) (q r : Word) :
    (divisionStep d b q r).1.length=q.length+1 ∧
    (divisionStep d b q r).2.length≤max (r.length+1) d.length := by
  exact ⟨rfl,reduceRemainder_length (b::r) d⟩

/-- Dividend bits are visited from most significant to least significant.
Pushing each quotient bit builds the little-endian quotient directly. -/
def divideScan (d : Word) : Word → Word → Word → Word × Word
  | [],q,r => (q,r)
  | b::bs,q,r =>
      let next := divisionStep d b q r
      divideScan d bs next.1 next.2

theorem divideScan_value (d bits q r : Word) (hr : value r<value d) :
    value (divideScan d bits q r).1*value d+value (divideScan d bits q r).2 =
      BinaryTarget.evalBits (value q*value d+value r) bits ∧
    value (divideScan d bits q r).2<value d := by
  induction bits generalizing q r with
  | nil => exact ⟨rfl,hr⟩
  | cons b bs ih =>
    have hs := divisionStep_value d b q r hr
    have hh := ih (divisionStep d b q r).1 (divisionStep d b q r).2 hs.2
    refine ⟨?_,hh.2⟩
    change value (divideScan d bs (divisionStep d b q r).1 (divisionStep d b q r).2).1*value d+
      value (divideScan d bs (divisionStep d b q r).1 (divisionStep d b q r).2).2 = _
    rw [hh.1,hs.1]
    rfl

/-- A length reserve decreases by one on each scanned bit. The bound
holds even for padded operands, without any canonical-representation promise. -/
theorem divideScan_lengths (d bits q r : Word) (B : Nat)
    (hq : q.length+bits.length≤B) (hr : r.length+bits.length≤B)
    (hd : d.length+bits.length≤B) :
    (divideScan d bits q r).1.length≤B ∧ (divideScan d bits q r).2.length≤B := by
  induction bits generalizing q r with
  | nil => simpa [divideScan] using And.intro hq hr
  | cons b bs ih =>
    have hl := divisionStep_lengths d b q r
    have h1 : (divisionStep d b q r).1.length+bs.length≤B := by simp only [List.length_cons] at hq; omega
    have h2 : (divisionStep d b q r).2.length+bs.length≤B := by
      simp only [List.length_cons] at hr hd
      omega
    exact ih _ _ h1 h2 (by simp only [List.length_cons] at hd; omega)

def divide (a d : Word) : Word × Word :=
  if wordZero d then ([],a) else divideScan d a.reverse [] []

/-- Exact quotient and remainder over ordinary natural numbers, including
zero divisors. No repeated-subtraction-by-magnitude algorithm is used. -/
theorem divide_value (a d : Word) :
    value (divide a d).1=value a/value d ∧ value (divide a d).2=value a%value d := by
  cases hz : wordZero d
  · have hd := (wordZero_false d).mp hz
    have hs := divideScan_value d a.reverse [] [] (by simpa [value] using hd)
    have he : value (divideScan d a.reverse [] []).1*value d+
        value (divideScan d a.reverse [] []).2=value a := by
      simpa [value,evalBits_reverse] using hs.1
    simp only [divide,hz,Bool.false_eq_true,↓reduceIte]
    constructor
    · calc
        _ = (value (divideScan d a.reverse [] []).2+
            value (divideScan d a.reverse [] []).1*value d)/value d := by
          rw [Nat.add_mul_div_right _ _ hd,Nat.div_eq_of_lt hs.2]
          simp
        _ = value a/value d := by rw [Nat.add_comm,he]
    · calc
        _ = (value (divideScan d a.reverse [] []).1*value d+
            value (divideScan d a.reverse [] []).2)%value d := by
          rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hs.2]
        _ = value a%value d := by rw [he]
  · have hd := (wordZero_correct d).mp hz
    simp [divide,hz,hd,value]

theorem divide_lengths (a d : Word) :
    (divide a d).1.length≤a.length+d.length ∧ (divide a d).2.length≤a.length+d.length := by
  cases hz : wordZero d
  · simp only [divide,hz,Bool.false_eq_true,↓reduceIte]
    apply divideScan_lengths
    all_goals simp <;> omega
  · simp [divide,hz]

end ConvexUnfolding.TargetRuntime.BinaryArithmetic
