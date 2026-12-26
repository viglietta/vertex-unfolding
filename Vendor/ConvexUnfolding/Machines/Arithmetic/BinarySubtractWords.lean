module

public import ConvexUnfolding.Machines.Arithmetic.BinaryWords

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Binary borrow arithmetic on arbitrary little-endian words. The final borrow
is the unsigned comparison result, and the emitted bits give the exact
difference whenever subtraction does not underflow.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryArithmetic

open Complexity Lean.Grind

theorem value_lt_pow_length (a : Word) : value a<2^a.length := by
  induction a with
  | nil => simp [value]
  | cons b bs ih =>
    cases b <;> simp only [value,bit,Bool.false_eq_true,↓reduceIte,List.length_cons,Nat.pow_succ]
    all_goals omega

def differenceBit (borrow a b : Bool) : Bool := (a.xor b).xor borrow
def borrowBit (borrow a b : Bool) : Bool := ((!a) && (b || borrow)) || (b && borrow)

theorem fullSubtractor (borrow a b : Bool) :
    bit a+2*bit (borrowBit borrow a b)=bit b+bit borrow+bit (differenceBit borrow a b) := by
  cases borrow <;> cases a <;> cases b <;> decide

/-- The first component is the final borrow; the second has exactly the
maximum operand width and contains the ordinary emitted difference bits. -/
def subCarry : Bool → Word → Word → Bool × Word
  | borrow,[],[] => (borrow,[])
  | borrow,a::as,[] =>
      let rest := subCarry (borrowBit borrow a false) as []
      (rest.1,differenceBit borrow a false::rest.2)
  | borrow,[],b::bs =>
      let rest := subCarry (borrowBit borrow false b) [] bs
      (rest.1,differenceBit borrow false b::rest.2)
  | borrow,a::as,b::bs =>
      let rest := subCarry (borrowBit borrow a b) as bs
      (rest.1,differenceBit borrow a b::rest.2)
termination_by _ a b => a.length+b.length

theorem subCarry_length (borrow : Bool) (a b : Word) :
    (subCarry borrow a b).2.length=max a.length b.length := by
  induction a generalizing borrow b with
  | nil =>
    induction b generalizing borrow with
    | nil => simp [subCarry]
    | cons b bs ih => simp [subCarry,ih]
  | cons a as ih =>
    cases b with
    | nil => simp [subCarry,ih]
    | cons b bs => simp [subCarry,ih]

/-- Exact unsigned borrow identity. The high overflow term uses only the
represented width; no numerical-magnitude loop occurs. -/
theorem subCarry_value (borrow : Bool) (a b : Word) :
    value a+2^(max a.length b.length)*bit (subCarry borrow a b).1 =
      value b+bit borrow+value (subCarry borrow a b).2 := by
  induction a generalizing borrow b with
  | nil =>
    induction b generalizing borrow with
    | nil => simp [subCarry,value]
    | cons b bs ih =>
      have hh := ih (borrowBit borrow false b)
      have hf := fullSubtractor borrow false b
      simp only [value,List.length_nil,List.length_cons,Nat.zero_max,subCarry,
        Nat.pow_succ] at hh ⊢
      simp only [show bit false=0 from rfl] at hf
      grind
  | cons a as ih =>
    cases b with
    | nil =>
      have hh := ih (borrowBit borrow a false) []
      have hf := fullSubtractor borrow a false
      simp only [value,List.length_nil,List.length_cons,Nat.max_zero,subCarry,
        Nat.pow_succ] at hh ⊢
      simp only [show bit false=0 from rfl] at hf
      grind
    | cons b bs =>
      have hh := ih (borrowBit borrow a b) bs
      have hf := fullSubtractor borrow a b
      simp only [value,List.length_cons,Nat.add_max_add_right,subCarry,Nat.pow_succ]
      grind

def less (a b : Word) : Bool := (subCarry false a b).1
def difference (a b : Word) : Word := (subCarry false a b).2
def subtract (a b : Word) : Word := if less a b then [] else difference a b

/-- Final borrow is exactly ordinary natural-number comparison. -/
theorem less_correct (a b : Word) : less a b=true ↔ value a<value b := by
  have hv := subCarry_value false a b
  have hl := value_lt_pow_length (subCarry false a b).2
  rw [subCarry_length] at hl
  unfold less
  cases hb : (subCarry false a b).1 <;>
    simp only [hb,bit,Bool.false_eq_true,↓reduceIte,Nat.mul_zero,Nat.mul_one,Nat.add_zero] at hv
  · constructor
    · intro h; cases h
    · intro h; omega
  · constructor
    · intro _; omega
    · intro _; rfl

theorem less_false_iff (a b : Word) : less a b=false ↔ value b≤value a := by
  have h := less_correct a b
  cases hb : less a b <;> simp_all <;> omega

theorem difference_value_of_le (a b : Word) (h : value b≤value a) :
    value a=value b+value (difference a b) := by
  have hl := (less_false_iff a b).mpr h
  have hv := subCarry_value false a b
  change (subCarry false a b).1=false at hl
  simpa [hl,bit,difference] using hv

/-- Truncated binary subtraction implements the registered natural-number
subtraction operation on every pair of representations. -/
theorem subtract_value (a b : Word) : value (subtract a b)=value a-value b := by
  by_cases h : less a b=true
  · have hh := (less_correct a b).mp h
    simp [subtract,h,value,Nat.sub_eq_zero_of_le (Nat.le_of_lt hh)]
  · have hf : less a b=false := by cases hh : less a b <;> simp_all
    have hh := difference_value_of_le a b ((less_false_iff a b).mp hf)
    simp only [subtract,hf,Bool.false_eq_true,↓reduceIte]
    omega

theorem difference_length (a b : Word) :
    (difference a b).length=max a.length b.length := subCarry_length false a b

theorem subtract_length (a b : Word) : (subtract a b).length≤a.length+b.length := by
  unfold subtract
  split
  · simp
  · rw [difference_length]
    omega

theorem subCarry_step (borrow : Bool) (a b : Word) (h : a≠[] ∨ b≠[]) :
    subCarry borrow a b =
      let rest := subCarry (borrowBit borrow (a.headD false) (b.headD false)) a.tail b.tail
      (rest.1,differenceBit borrow (a.headD false) (b.headD false)::rest.2) := by
  cases a <;> cases b <;> simp_all [subCarry]

end ConvexUnfolding.TargetRuntime.BinaryArithmetic
