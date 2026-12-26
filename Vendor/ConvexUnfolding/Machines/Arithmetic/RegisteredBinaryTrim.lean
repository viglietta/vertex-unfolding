module

public import ConvexUnfolding.Machines.Arithmetic.BinaryTrim
public import ConvexUnfolding.Machines.Arithmetic.RegisteredBinaryAdd

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Registered total binary canonicalization, with actual single-tape output
and polynomial runtime inherited from the counted primitive program.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryArithmetic

open Complexity Complexity.StackProgram

def trimming := trimProgram (k:=6) 0 4
def trimmingStack : StackMachine.Machine := StackProgram.compile trimming trimProgramEncoding
def trimmingBound (L : Nat) := 6*L+6
def trimmingMachine : Machine := StackCompile.compile trimmingStack
def trimmingRegisteredBudget (L : Nat) := StackCompile.budget trimmingStack L (trimmingBound L)

theorem trimmingBound_polynomial : PolynomialBound trimmingBound :=
  ((PolynomialBound.constant 6).mul PolynomialBound.identity).add (PolynomialBound.constant 6)

theorem trimmingStack_runs (w : Word) :
    ∃t out, t≤trimmingBound w.length ∧
      StackMachine.runInput trimmingStack t w=some (true,out) ∧ out 0=trim w := by
  obtain ⟨t,ht,he⟩ := trimProgram_runs (k:=6) 0 4 (by decide) (StackPair.initial w)
    (by simp [StackPair.initial,StackPair.input])
  have ho : (StackMachine.set (StackPair.initial w) 0 (trim w)) 0=trim w := by simp
  refine ⟨t,StackMachine.set (StackPair.initial w) 0 (trim w),?_,?_,ho⟩
  · simpa [trimmingBound,StackPair.initial,StackPair.input] using ht
  · have he' : Exec trimming trimming.start (StackPair.initial w) t
        (true,StackMachine.set (StackPair.initial w) 0 (trim w)) := by
      simpa [trimming,StackPair.initial,StackPair.input] using he
    exact compile_exec trimProgramEncoding he'

theorem trimmingMachine_runs (w : Word) :
    ∃t tape, t≤trimmingRegisteredBudget w.length ∧
      runInput trimmingMachine t w=some (true,tape) ∧ tape.output=trim w := by
  obtain ⟨t,out,ht,he,ho⟩ := trimmingStack_runs w
  obtain ⟨s,tape,hs,hr,hout⟩ := StackCompile.simulate trimmingStack t w (true,out) he
  exact ⟨s,tape,Nat.le_trans hs (StackCompile.budget_mono trimmingStack w.length ht),
    hr,hout.trans ho⟩

theorem trimmingMachine_polynomialTime : PolynomialTimeMachine trimmingMachine := by
  apply StackCompile.polynomialTimeMachine_of_stack trimmingStack trimmingBound trimmingBound_polynomial
  intro w
  obtain ⟨t,out,ht,he,_⟩ := trimmingStack_runs w
  exact ⟨t,true,out,ht,he⟩

theorem trim_polyTime : PolyTime trim := by
  obtain ⟨c,k,hbound⟩ := StackCompile.polynomialBound_budget
    trimmingStack trimmingBound trimmingBound_polynomial
  refine ⟨trimmingMachine,c,k,?_⟩
  intro w
  obtain ⟨t,tape,ht,he,ho⟩ := trimmingMachine_runs w
  exact ⟨t,tape,Nat.le_trans ht (hbound w.length),he,ho⟩

end ConvexUnfolding.TargetRuntime.BinaryArithmetic
