module

public import ConvexUnfolding.Machines.BinaryGammaOutput

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Unconditional registered machine for the actual CUN gamma natural parser.
Its output explicitly tags failure or returns a canonical binary natural
and the exact suffix. Encoded numeric magnitudes have no size assumption.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryGamma

open Complexity Complexity.StackProgram BinaryArithmetic

theorem bound_polynomial : PolynomialBound bound :=
  ((PolynomialBound.constant 29).mul PolynomialBound.identity).add (PolynomialBound.constant 60)

def stack : StackMachine.Machine := StackProgram.compile program programEncoding
def machine : Machine := StackCompile.compile stack
def registeredBudget (L : Nat) := StackCompile.budget stack L (bound L)

theorem stack_runs (bits : Word) :
    ∃t out, t≤bound bits.length ∧
      StackMachine.runInput stack t bits=some (true,out) ∧ out 0=wordFunction bits := by
  obtain ⟨t,out,ht,he,ho⟩ := program_runs bits
  exact ⟨t,out,ht,compile_exec programEncoding he,ho⟩

theorem machine_runs (bits : Word) :
    ∃t tape, t≤registeredBudget bits.length ∧
      runInput machine t bits=some (true,tape) ∧ tape.output=wordFunction bits := by
  obtain ⟨t,out,ht,he,ho⟩ := stack_runs bits
  obtain ⟨s,tape,hs,hr,hout⟩ := StackCompile.simulate stack t bits (true,out) he
  exact ⟨s,tape,Nat.le_trans hs (StackCompile.budget_mono stack bits.length ht),hr,hout.trans ho⟩

theorem machine_polynomialTime : PolynomialTimeMachine machine := by
  apply StackCompile.polynomialTimeMachine_of_stack stack bound bound_polynomial
  intro bits
  obtain ⟨t,out,ht,he,_⟩ := stack_runs bits
  exact ⟨t,true,out,ht,he⟩

theorem wordFunction_polyTime : PolyTime wordFunction := by
  obtain ⟨c,k,hbound⟩ := StackCompile.polynomialBound_budget stack bound bound_polynomial
  refine ⟨machine,c,k,?_⟩
  intro bits
  obtain ⟨t,tape,ht,he,ho⟩ := machine_runs bits
  exact ⟨t,tape,Nat.le_trans ht (hbound bits.length),he,ho⟩

theorem wordFunction_decodes (bits : Word) (n : Nat) (tail : Word)
    (h : BinaryTarget.parseNat bits=some (n,tail)) :
    ∃v, wordFunction bits=true::pairWords v tail ∧ value v=n ∧ Canonical v ∧
      v.length+tail.length≤bits.length := by
  have hn := decode_numeric bits
  cases hd : decode bits with
  | none => simp [hd,h] at hn
  | some pair =>
    rcases pair with ⟨v,last⟩
    simp only [hd,Option.map_some,numeric,h,Option.some.injEq,Prod.mk.injEq] at hn
    rcases hn with ⟨hv,rfl⟩
    have hsem := decode_some bits v last hd
    exact ⟨v,by simp [wordFunction,hd],hv,hsem.2.1,hsem.2.2⟩

theorem wordFunction_failure_iff (bits : Word) :
    wordFunction bits=[false] ↔ BinaryTarget.parseNat bits=none := by
  rw [←decode_none_iff]
  cases hd : decode bits with
  | none => simp [wordFunction,hd]
  | some pair => cases pair; simp [wordFunction,hd]

/-- The actual registered physical output refines the unchanged CUN
natural parser, retaining its exact suffix and canonical binary value. -/
theorem machine_decodes (bits : Word) (n : Nat) (tail : Word)
    (h : BinaryTarget.parseNat bits=some (n,tail)) :
    ∃t tape v, t≤registeredBudget bits.length ∧
      runInput machine t bits=some (true,tape) ∧ tape.output=true::pairWords v tail ∧
      value v=n ∧ Canonical v ∧ v.length+tail.length≤bits.length := by
  obtain ⟨v,hout,hv,hc,hl⟩ := wordFunction_decodes bits n tail h
  obtain ⟨t,tape,ht,he,ho⟩ := machine_runs bits
  exact ⟨t,tape,v,ht,he,ho.trans hout,hv,hc,hl⟩

theorem machine_failure_output (bits : Word) (h : BinaryTarget.parseNat bits=none) :
    ∃t tape, t≤registeredBudget bits.length ∧
      runInput machine t bits=some (true,tape) ∧ tape.output=[false] := by
  obtain ⟨t,tape,ht,he,ho⟩ := machine_runs bits
  exact ⟨t,tape,ht,he,ho.trans ((wordFunction_failure_iff bits).mpr h)⟩

end ConvexUnfolding.TargetRuntime.BinaryGamma
