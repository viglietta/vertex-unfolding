module

public import ConvexUnfolding.Machines.Arithmetic.BinaryGCDLoop

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Registered total binary Euclidean gcd. Its concrete division and trimming
graphs, representation-size invariant and logarithmic iteration bound
discharge every correctness/runtime premise of the inherited machine model.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryArithmetic

open Complexity Complexity.StackProgram Division GCD

theorem gcdStepBudget_polynomial : PolynomialBound GCD.stepBudget := by
  have hdouble : PolynomialBound (fun L => 2*L) :=
    (PolynomialBound.constant 2).mul PolynomialBound.identity
  have hinner : PolynomialBound (fun L => 21*(2*L)+26) :=
    ((PolynomialBound.constant 21).mul hdouble).add (PolynomialBound.constant 26)
  exact (((hdouble.mul hinner).add ((PolynomialBound.constant 8).mul hdouble)).add
    (PolynomialBound.constant 12)).add
    ((PolynomialBound.constant 28).mul PolynomialBound.identity) |>.add (PolynomialBound.constant 24)

theorem gcdBound_polynomial : PolynomialBound gcdBound :=
  (((PolynomialBound.constant 2).mul PolynomialBound.identity).add
    (PolynomialBound.constant 1)).mul gcdStepBudget_polynomial

theorem gcdStackBudget_expanded (L : Nat) :
    PairArithmetic.budget gcdBound L=168*L*L*L+276*L*L+178*L+56 := by
  simp only [PairArithmetic.budget,gcdBound,GCD.stepBudget,calculationBound,divisionStepBudget]
  grind

def gcdWord : Word → Word := PairArithmetic.wordFunction gcdWords
def gcdMachine : Machine := PairArithmetic.machine gcdProgram gcdProgramEncoding
def gcdRegisteredBudget := PairArithmetic.registeredBudget gcdProgram gcdProgramEncoding gcdBound

theorem gcdMachine_runs (w : Word) :
    ∃t tape, t≤gcdRegisteredBudget w.length ∧
      runInput gcdMachine t w=some (true,tape) ∧ tape.output=gcdWord w :=
  PairArithmetic.machine_runs gcdProgram gcdProgramEncoding gcdWords gcdBound gcd_unpacked w

theorem gcdMachine_polynomialTime : PolynomialTimeMachine gcdMachine :=
  PairArithmetic.machine_polynomial gcdProgram gcdProgramEncoding gcdWords gcdBound
    gcdBound_polynomial gcd_unpacked

theorem gcdWord_polyTime : PolyTime gcdWord :=
  PairArithmetic.wordFunction_polyTime gcdProgram gcdProgramEncoding gcdWords gcdBound
    gcdBound_polynomial gcd_unpacked

theorem gcdWord_malformed (w : Word) (h : StackPair.decodePair w=none) : gcdWord w=[] := by
  simp [gcdWord,PairArithmetic.wordFunction,h]

/-- Every pair of arbitrary binary representations produces the ordinary
natural gcd in canonical binary form, with a physical single-tape run and
an input-length polynomial clock. This includes `(0,0)` and padded zeros. -/
theorem gcdMachine_computes (a d : Word) :
    ∃t tape, t≤gcdRegisteredBudget (pairWords a d).length ∧
      runInput gcdMachine t (pairWords a d)=some (true,tape) ∧
      value tape.output=Nat.gcd (value a) (value d) ∧ Canonical tape.output ∧
      tape.output.length≤a.length+d.length := by
  obtain ⟨t,tape,ht,he,ho⟩ := gcdMachine_runs (pairWords a d)
  change tape.output=PairArithmetic.wordFunction gcdWords (pairWords a d) at ho
  rw [PairArithmetic.wordFunction_pair] at ho
  exact ⟨t,tape,ht,he,by rw [ho,gcdWords_value],by rw [ho]; exact gcdWords_canonical a d,
    by rw [ho]; exact gcdWords_length a d (a.length+d.length) (by omega) (by omega)⟩

end ConvexUnfolding.TargetRuntime.BinaryArithmetic
