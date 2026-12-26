module

public import ConvexUnfolding.Machines.Arithmetic.BinaryDivideProgram

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Unconditional registered-machine and `PolyTime` theorems for total binary
quotient and remainder. Every execution and runtime premise of the shared
registration theorem is discharged by the concrete long-division graph.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryArithmetic

open Complexity Complexity.StackProgram Division

theorem divisionBound_polynomial : PolynomialBound divisionBound :=
  ((PolynomialBound.identity.mul
    (((PolynomialBound.constant 21).mul PolynomialBound.identity).add
      (PolynomialBound.constant 26))).add
    ((PolynomialBound.constant 24).mul PolynomialBound.identity)).add
    (PolynomialBound.constant 32)

theorem divisionStackBudget_expanded (L : Nat) :
    PairArithmetic.budget divisionBound L=21*L*L+60*L+52 := by
  simp only [PairArithmetic.budget,divisionBound,divisionStepBudget]
  grind

def divideWord : Word → Word := PairArithmetic.wordFunction divisionPair
def divisionMachine : Machine := PairArithmetic.machine divisionProgram divisionProgramEncoding
def divisionRegisteredBudget :=
  PairArithmetic.registeredBudget divisionProgram divisionProgramEncoding divisionBound

theorem divisionMachine_runs (w : Word) :
    ∃t tape, t≤divisionRegisteredBudget w.length ∧
      runInput divisionMachine t w=some (true,tape) ∧ tape.output=divideWord w :=
  PairArithmetic.machine_runs divisionProgram divisionProgramEncoding divisionPair divisionBound
    division_unpacked w

theorem divisionMachine_polynomialTime : PolynomialTimeMachine divisionMachine :=
  PairArithmetic.machine_polynomial divisionProgram divisionProgramEncoding divisionPair divisionBound
    divisionBound_polynomial division_unpacked

theorem divideWord_polyTime : PolyTime divideWord :=
  PairArithmetic.wordFunction_polyTime divisionProgram divisionProgramEncoding divisionPair divisionBound
    divisionBound_polynomial division_unpacked

theorem divideWord_malformed (w : Word) (h : StackPair.decodePair w=none) : divideWord w=[] := by
  simp [divideWord,PairArithmetic.wordFunction,h]

/-- The actual registered single-tape machine writes a decodable pair of
ordinary natural quotient and remainder, with binary output-length bounds.
This includes zero divisors and noncanonical padded binary representations. -/
theorem divisionMachine_divides (a d : Word) :
    ∃t tape q r, t≤divisionRegisteredBudget (pairWords a d).length ∧
      runInput divisionMachine t (pairWords a d)=some (true,tape) ∧
      tape.output=pairWords q r ∧ value q=value a/value d ∧ value r=value a%value d ∧
      q.length≤a.length+d.length ∧ r.length≤a.length+d.length ∧
      tape.output.length≤3*(a.length+d.length)+1 := by
  obtain ⟨t,tape,ht,he,ho⟩ := divisionMachine_runs (pairWords a d)
  change tape.output=PairArithmetic.wordFunction divisionPair (pairWords a d) at ho
  rw [PairArithmetic.wordFunction_pair] at ho
  have hv := divide_value a d
  have hl := divide_lengths a d
  refine ⟨t,tape,(divide a d).1,(divide a d).2,ht,he,ho,hv.1,hv.2,hl.1,hl.2,?_⟩
  rw [ho]
  simp only [divisionPair,pairWords,List.length_append,List.length_replicate,List.length_cons]
  omega

end ConvexUnfolding.TargetRuntime.BinaryArithmetic
