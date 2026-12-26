module

public import Complexity.Composition

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

From a registered polynomial-time transducer to an actual decision machine.
The stack program simulates the supplied tape machine with the inherited
normalized simulator and then executes one `peek` at the first output cell.
The resulting halt Boolean is the first output bit, with an absent bit read
as false. Every simulated step, the cleanup and the final test are counted.

This module assigns no runtime to any particular target verifier: the
transducer and its `PolyTime` proof are hypotheses of the closure theorems.
-/

@[expose] public section
namespace ConvexUnfolding.SectionF.RegisteredBitDecision

open Complexity Complexity.StackProgram

/-- Three control states: one peek at register zero, then one of two halts. -/
def headTest : Program 2 (Fin 3) where
  start := 0
  code := fun q => if q=0 then .peek 0 1 1 2 else if q=1 then .halt false else .halt true

theorem headTest_runs (r : StackMachine.Registers 2) :
    Exec headTest headTest.start r 2 ((r 0).headD false,r) := by
  have h1 : StackProgram.step headTest 0 r=.inr ((if (r 0).headD false then 2 else 1),r) := by
    cases h : r 0 with
    | nil => simp [StackProgram.step,headTest,h,StackMachine.branch]
    | cons x xs => cases x <;> simp [StackProgram.step,headTest,h,StackMachine.branch]
  have h2 : StackProgram.step headTest (if (r 0).headD false then 2 else 1) r=
      .inl ((r 0).headD false,r) := by
    cases (r 0).headD false <;> simp [StackProgram.step,headTest]
  exact Exec.next h1 (Exec.halt h2)

def program (M : Machine) := seq (TapeToStacks.normalized M) headTest
def encoding (M : Machine) := (TapeToStacks.normalEncoding M).sum (Encoding.fin 2)
def stack (M : Machine) : StackMachine.Machine := StackProgram.compile (program M) (encoding M)
def machine (M : Machine) : Machine := StackCompile.compile (stack M)
def cost (c k n : Nat) : Nat := 18*(n+powerBound c k n+2)+2

theorem cost_polynomial (c k : Nat) : PolynomialBound (cost c k) :=
  ((PolynomialBound.constant 18).mul
    ((PolynomialBound.identity.add (PolynomialBound.power c k)).add
      (PolynomialBound.constant 2))).add (PolynomialBound.constant 2)

/-- The counted stack execution: simulation, extraction and one head test. -/
theorem stack_runs (M : Machine) (fuel : Nat) (input : Word) (tape : Tape)
    (h : runInput M fuel input=some (true,tape)) :
    ∃t out, t≤18*(input.length+fuel+2)+2 ∧
      StackMachine.runInput (stack M) t input=some (tape.output.headD false,out) := by
  obtain ⟨t,ht,he⟩ := TapeToStacks.exec_normalized M fuel input tape h
  have hh := headTest_runs (TapeToStacks.regs tape.output [] [])
  have hall := compile_exec (encoding M) (exec_seq (TapeToStacks.normalized M) headTest he hh)
  rw [TapeToStacks.regs_zero] at hall
  have hrun : StackMachine.runInput (stack M) (t+2) input=
      StackMachine.run (stack M) (t+2)
        ⟨(encoding M).encode (.inl (TapeToStacks.normalized M).start),
          TapeToStacks.regs input [] []⟩ := by
    unfold StackMachine.runInput StackMachine.initial
    rw [←TapeToStacks.registers_initial input]
    rfl
  exact ⟨t+2,TapeToStacks.regs tape.output [] [],by omega,hrun.trans hall⟩

/-- Every registered transducer yields a total polynomial-time decision
machine accepting exactly the words whose first output bit is true. -/
theorem decision_of_polyTime (f : Word → Word) (hf : PolyTime f) :
    ∃D : Machine, PolynomialTimeMachine D ∧
      ∀w, Accepts D w ↔ (f w).headD false=true := by
  obtain ⟨M,c,k,hM⟩ := hf
  have hruns : ∀w, ∃t out, t≤cost c k w.length ∧
      StackMachine.runInput (stack M) t w=some ((f w).headD false,out) := by
    intro w
    obtain ⟨fuel,tape,hfuel,hrun,hout⟩ := hM w
    obtain ⟨t,out,ht,hs⟩ := stack_runs M fuel w tape hrun
    refine ⟨t,out,?_,by rw [←hout]; exact hs⟩
    unfold cost
    omega
  refine ⟨machine M,?_,?_⟩
  · apply StackCompile.polynomialTimeMachine_of_stack (stack M) (cost c k) (cost_polynomial c k)
    intro w
    obtain ⟨t,out,ht,hs⟩ := hruns w
    exact ⟨t,(f w).headD false,out,ht,hs⟩
  · intro w
    obtain ⟨t,out,_,hs⟩ := hruns w
    have ha := StackCompile.accepts_iff (stack M) w ⟨t,(f w).headD false,out,hs⟩
    constructor
    · intro h
      obtain ⟨s,other,ho⟩ := ha.mp h
      have heq := StackMachine.run_deterministic (stack M) (StackMachine.initial (stack M) w) hs ho
      exact congrArg Prod.fst heq
    · intro h
      apply ha.mpr
      rw [h] at hs
      exact ⟨t,out,hs⟩

/-- Deterministic polynomial-time decision from a one-bit transducer. -/
theorem inP_of_bit (f : Word → Word) (hf : PolyTime f) (L : Language)
    (hL : ∀w, L w ↔ (f w).headD false=true) : InP L := by
  obtain ⟨D,hD,hacc⟩ := decision_of_polyTime f hf
  exact ⟨D,hD,fun w => (hL w).trans (hacc w).symm⟩

/-- NP membership from a registered transducer on `pairWords instance witness`
whose first output bit is the Boolean verifier. The witness length bound is
the framework's `powerBound`. -/
theorem inNP_of_bit_verifier (V : Word → Word) (hV : PolyTime V)
    (check : Word → Word → Bool)
    (hbit : ∀x w, (V (pairWords x w)).headD false=check x w)
    (c k : Nat) (L : Language)
    (hL : ∀x, L x ↔ ∃w : Word, w.length≤powerBound c k x.length ∧ check x w=true) :
    InNP L := by
  obtain ⟨D,hD,hacc⟩ := decision_of_polyTime V hV
  refine ⟨D,c,k,hD,?_⟩
  intro x
  rw [hL x]
  constructor
  · rintro ⟨w,hw,hc⟩
    exact ⟨w,hw,(hacc _).mpr ((hbit x w).trans hc)⟩
  · rintro ⟨w,hw,ha⟩
    exact ⟨w,hw,(hbit x w).symm.trans ((hacc _).mp ha)⟩

end ConvexUnfolding.SectionF.RegisteredBitDecision
