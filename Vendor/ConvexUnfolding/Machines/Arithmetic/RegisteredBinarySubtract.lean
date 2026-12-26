module

public import ConvexUnfolding.Machines.Arithmetic.BinarySubtract
public import ConvexUnfolding.Machines.Arithmetic.RegisteredPairArithmetic

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Concrete registered unsigned comparison and truncated binary subtraction.
All primitive program/runtime premises of the shared registration theorem
are discharged below by the actual finite borrow machine.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryArithmetic

open Complexity Complexity.StackProgram

def subtractionBound (L : Nat) : Nat := 5*L+5
def comparisonBound (L : Nat) : Nat := 4*L+7

theorem subtractionBound_polynomial : PolynomialBound subtractionBound :=
  ((PolynomialBound.constant 5).mul PolynomialBound.identity).add (PolynomialBound.constant 5)

theorem comparisonBound_polynomial : PolynomialBound comparisonBound :=
  ((PolynomialBound.constant 4).mul PolynomialBound.identity).add (PolynomialBound.constant 7)

theorem subtraction_unpacked (L : Nat) (a b : Word) (hlen : a.length+b.length≤L) :
    ∃t out, t≤subtractionBound L ∧
      Exec subtractProgram subtractProgram.start (StackPair.unpacked a b) t (true,out) ∧
      out 0=subtract a b := by
  obtain ⟨t,ht,he⟩ := subtractProgram_runs a b (StackPair.unpacked a b)
    (by simp [StackPair.unpacked,StackPair.input])
    (by simp [StackPair.unpacked,StackPair.input,StackPair.certificate])
    (by simp [StackPair.unpacked,StackPair.input,StackPair.certificate])
  exact ⟨t,binaryResult (StackPair.unpacked a b) (subtract a b),by unfold subtractionBound; omega,
    he,by simp [binaryResult]⟩

theorem comparison_unpacked (L : Nat) (a b : Word) (hlen : a.length+b.length≤L) :
    ∃t out, t≤comparisonBound L ∧
      Exec compareProgram compareProgram.start (StackPair.unpacked a b) t (true,out) ∧
      out 0=[less a b] := by
  obtain ⟨t,ht,he⟩ := compareProgram_runs a b (StackPair.unpacked a b)
    (by simp [StackPair.unpacked,StackPair.input])
    (by simp [StackPair.unpacked,StackPair.input,StackPair.certificate])
    (by simp [StackPair.unpacked,StackPair.input,StackPair.certificate])
  exact ⟨t,binaryResult (StackPair.unpacked a b) [less a b],by unfold comparisonBound; omega,
    he,by simp [binaryResult]⟩

def subtractWord : Word → Word := PairArithmetic.wordFunction subtract
def compareWord : Word → Word := PairArithmetic.wordFunction (fun a b => [less a b])

def subtractionMachine : Machine := PairArithmetic.machine subtractProgram subtractProgramEncoding
def comparisonMachine : Machine := PairArithmetic.machine compareProgram compareProgramEncoding

def subtractionRegisteredBudget :=
  PairArithmetic.registeredBudget subtractProgram subtractProgramEncoding subtractionBound
def comparisonRegisteredBudget :=
  PairArithmetic.registeredBudget compareProgram compareProgramEncoding comparisonBound

theorem subtractionMachine_runs (w : Word) :
    ∃t tape, t≤subtractionRegisteredBudget w.length ∧
      runInput subtractionMachine t w=some (true,tape) ∧ tape.output=subtractWord w :=
  PairArithmetic.machine_runs subtractProgram subtractProgramEncoding subtract subtractionBound
    subtraction_unpacked w

theorem comparisonMachine_runs (w : Word) :
    ∃t tape, t≤comparisonRegisteredBudget w.length ∧
      runInput comparisonMachine t w=some (true,tape) ∧ tape.output=compareWord w :=
  PairArithmetic.machine_runs compareProgram compareProgramEncoding (fun a b => [less a b])
    comparisonBound comparison_unpacked w

theorem subtractionMachine_polynomialTime : PolynomialTimeMachine subtractionMachine :=
  PairArithmetic.machine_polynomial subtractProgram subtractProgramEncoding subtract subtractionBound
    subtractionBound_polynomial subtraction_unpacked

theorem comparisonMachine_polynomialTime : PolynomialTimeMachine comparisonMachine :=
  PairArithmetic.machine_polynomial compareProgram compareProgramEncoding (fun a b => [less a b])
    comparisonBound comparisonBound_polynomial comparison_unpacked

theorem subtractWord_polyTime : PolyTime subtractWord :=
  PairArithmetic.wordFunction_polyTime subtractProgram subtractProgramEncoding subtract subtractionBound
    subtractionBound_polynomial subtraction_unpacked

theorem compareWord_polyTime : PolyTime compareWord :=
  PairArithmetic.wordFunction_polyTime compareProgram compareProgramEncoding (fun a b => [less a b])
    comparisonBound comparisonBound_polynomial comparison_unpacked

theorem less_eq_decide (a b : Word) : less a b=decide (value a<value b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,less_correct]

/-- The concrete registered subtraction machine writes natural truncated
subtraction and a linearly bounded binary representation on every pair. -/
theorem subtractionMachine_subtracts (a b : Word) :
    ∃t tape, t≤subtractionRegisteredBudget (pairWords a b).length ∧
      runInput subtractionMachine t (pairWords a b)=some (true,tape) ∧
      value tape.output=value a-value b ∧ tape.output.length≤a.length+b.length := by
  obtain ⟨t,tape,ht,he,ho⟩ := subtractionMachine_runs (pairWords a b)
  change tape.output=PairArithmetic.wordFunction subtract (pairWords a b) at ho
  rw [PairArithmetic.wordFunction_pair] at ho
  exact ⟨t,tape,ht,he,by rw [ho,subtract_value],by rw [ho]; exact subtract_length a b⟩

/-- The actual registered comparison output is exactly the truth value of
ordinary unsigned natural-number order. -/
theorem comparisonMachine_compares (a b : Word) :
    ∃t tape, t≤comparisonRegisteredBudget (pairWords a b).length ∧
      runInput comparisonMachine t (pairWords a b)=some (true,tape) ∧
      tape.output=[decide (value a<value b)] := by
  obtain ⟨t,tape,ht,he,ho⟩ := comparisonMachine_runs (pairWords a b)
  change tape.output=PairArithmetic.wordFunction (fun a b => [less a b]) (pairWords a b) at ho
  rw [PairArithmetic.wordFunction_pair,less_eq_decide] at ho
  exact ⟨t,tape,ht,he,ho⟩

end ConvexUnfolding.TargetRuntime.BinaryArithmetic
