module

public import ConvexUnfolding.Machines.RationalOutput

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Registered polynomial-time full-record rational transducer. The physical
tape output retains the sign, both canonical binary fields and the exact
unconsumed suffix, and tags every failure with `[false]`.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryRational

open Complexity Complexity.StackProgram BinaryArithmetic

namespace Output

theorem bound_polynomial : PolynomialBound bound :=
  ((PolynomialBound.constant 400).mul
    (PolynomialBound.identity.add BinaryRational.bound_polynomial)).add
      (PolynomialBound.constant 600)

def stack : StackMachine.Machine := StackProgram.compile program programEncoding
def machine : Machine := StackCompile.compile stack
def registeredBudget (L : Nat) := StackCompile.budget stack L (bound L)

theorem stack_runs (bits : Word) :
    ∃t out, t≤bound bits.length ∧
      StackMachine.runInput stack t bits=some (true,out) ∧ out 0=rationalWord bits := by
  obtain ⟨t,out,ht,he,ho⟩ := program_runs bits
  exact ⟨t,out,ht,compile_exec programEncoding he,ho⟩

theorem machine_runs (bits : Word) :
    ∃t tape, t≤registeredBudget bits.length ∧
      runInput machine t bits=some (true,tape) ∧ tape.output=rationalWord bits := by
  obtain ⟨t,out,ht,he,ho⟩ := stack_runs bits
  obtain ⟨s,tape,hs,hr,hout⟩ := StackCompile.simulate stack t bits (true,out) he
  exact ⟨s,tape,Nat.le_trans hs (StackCompile.budget_mono stack bits.length ht),hr,hout.trans ho⟩

theorem machine_polynomialTime : PolynomialTimeMachine machine := by
  apply StackCompile.polynomialTimeMachine_of_stack stack bound bound_polynomial
  intro bits
  obtain ⟨t,out,ht,he,_⟩ := stack_runs bits
  exact ⟨t,true,out,ht,he⟩

end Output

/-- The actual registered all-word rational parser returns its complete
binary record and suffix in a single tagged output word. -/
theorem rationalWord_polyTime : PolyTime rationalWord := by
  obtain ⟨c,k,hbound⟩ := StackCompile.polynomialBound_budget Output.stack Output.bound Output.bound_polynomial
  refine ⟨Output.machine,c,k,?_⟩
  intro bits
  obtain ⟨t,tape,ht,he,ho⟩ := Output.machine_runs bits
  exact ⟨t,tape,Nat.le_trans ht (hbound bits.length),he,ho⟩

theorem rationalWord_decodes (bits : Word) (q : BinaryTarget.RationalCode) (tail : Word)
    (h : BinaryTarget.parseRat bits=some (q,tail)) :
    ∃c : Code, rationalWord bits=true::c.negative::pairWords c.numerator (pairWords c.denominatorMinusOne tail) ∧
      c.numeric=q ∧ q.Canonical ∧ Canonical c.numerator ∧ Canonical c.denominatorMinusOne ∧
      c.numerator.length+c.denominatorMinusOne.length+tail.length≤bits.length := by
  have hn := parse_numeric bits
  cases hp : parse bits with
  | none => simp [hp,h] at hn
  | some pair =>
    rcases pair with ⟨c,last⟩
    simp only [hp,Option.map_some,h,Option.some.injEq,Prod.mk.injEq] at hn
    rcases hn with ⟨hq,rfl⟩
    have hsem := parse_some bits c last hp
    exact ⟨c,by simp [rationalWord,hp],hq,by rw [←hq]; exact hsem.2.1,
      hsem.2.2.1,hsem.2.2.2.1,hsem.2.2.2.2⟩

theorem rationalWord_failure_iff (bits : Word) :
    rationalWord bits=[false] ↔ BinaryTarget.parseRat bits=none := by
  rw [←parse_none_iff]
  cases hp : parse bits with
  | none => simp [rationalWord,hp]
  | some pair => cases pair; simp [rationalWord,hp]

/-- Physical registered execution with exact original-parser refinement. -/
theorem rational_machine_decodes (bits : Word) (q : BinaryTarget.RationalCode) (tail : Word)
    (h : BinaryTarget.parseRat bits=some (q,tail)) :
    ∃t tape, ∃c : Code, t≤Output.registeredBudget bits.length ∧
      runInput Output.machine t bits=some (true,tape) ∧
      tape.output=true::c.negative::pairWords c.numerator (pairWords c.denominatorMinusOne tail) ∧
      c.numeric=q ∧ q.Canonical ∧ Canonical c.numerator ∧ Canonical c.denominatorMinusOne ∧
      c.numerator.length+c.denominatorMinusOne.length+tail.length≤bits.length := by
  obtain ⟨c,hword,hq,hcanonical,hn,hd,hlen⟩ := rationalWord_decodes bits q tail h
  obtain ⟨t,tape,ht,he,ho⟩ := Output.machine_runs bits
  exact ⟨t,tape,c,ht,he,ho.trans hword,hq,hcanonical,hn,hd,hlen⟩

theorem rational_machine_failure_output (bits : Word) (h : BinaryTarget.parseRat bits=none) :
    ∃t tape, t≤Output.registeredBudget bits.length ∧
      runInput Output.machine t bits=some (true,tape) ∧ tape.output=[false] := by
  obtain ⟨t,tape,ht,he,ho⟩ := Output.machine_runs bits
  exact ⟨t,tape,ht,he,ho.trans ((rationalWord_failure_iff bits).mpr h)⟩

end ConvexUnfolding.TargetRuntime.BinaryRational
