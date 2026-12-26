module

public import ConvexUnfolding.Machines.Arithmetic.RegisteredBinaryAdd

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Reusable proved registration of concrete paired-word arithmetic programs.
The front end is the existing counted decoder and cleanup graph. Subsequent
modules instantiate this theorem with their actual proved finite programs;
no runtime/correctness field is inserted into a machine definition.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryArithmetic.PairArithmetic

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (set)

def wordFunction (f : Word → Word → Word) (w : Word) : Word :=
  match StackPair.decodePair w with
  | none => []
  | some (a,b) => f a b

@[simp] theorem wordFunction_pair (f : Word → Word → Word) (a b : Word) :
    wordFunction f (pairWords a b)=f a b := by simp [wordFunction]

def program {A : Type} (p : Program 6 A) :=
  StackThreeSAT.branchResult StackPair.unpack p (clear leftReg)

def encoding {A : Type} (e : Encoding A) := StackPair.unpackEncoding.sum (e.sum Encoding.bool)

def budget (bound : Nat → Nat) (L : Nat) : Nat := 10*L+20+bound L

/-- Counted composition of a concrete arithmetic execution with the actual
total framing decoder and malformed-input cleanup. -/
theorem program_runs {A : Type} (p : Program 6 A) (f : Word → Word → Word)
    (bound : Nat → Nat)
    (hp : ∀L a b, a.length+b.length≤L →
      ∃t out, t≤bound L ∧ Exec p p.start (StackPair.unpacked a b) t (true,out) ∧ out 0=f a b)
    (w : Word) :
    ∃t out, t≤budget bound w.length ∧
      Exec (program p) (program p).start (StackPair.initial w) t (true,out) ∧
      out 0=wordFunction f w := by
  obtain ⟨t,middle,ht,he,hs⟩ := StackPair.unpack_runs w
  cases hd : StackPair.decodePair w with
  | none =>
    have hf : Exec StackPair.unpack StackPair.unpack.start (StackPair.initial w)
        t (false,middle) := by simpa only [hd,Option.isSome_none] using he
    have hlen := StackThreeSAT.exec_length_le _ StackPair.unpackEncoding hf w.length
      (initial_lengths w) leftReg
    change (middle leftReg).length≤w.length+t at hlen
    have hall := StackThreeSAT.exec_branchResult_false StackPair.unpack p
      (clear leftReg) hf (exec_clear leftReg middle)
    exact ⟨t+((middle leftReg).length+2),set middle leftReg [],by unfold budget; omega,
      hall,by simp [wordFunction,hd]⟩
  | some pair =>
    rcases pair with ⟨a,b⟩
    have hmid := hs a b hd
    subst middle
    have he' : Exec StackPair.unpack StackPair.unpack.start (StackPair.initial w)
        t (true,StackPair.unpacked a b) := by simpa only [hd,Option.isSome_some] using he
    have hw := (StackPair.decodePair_eq_some_iff w a b).mp hd
    have hsize : a.length+b.length≤w.length := by rw [hw]; simp [pairWords]; omega
    obtain ⟨s,out,hbound,hbody,hout⟩ := hp w.length a b hsize
    have hall := StackThreeSAT.exec_branchResult_true StackPair.unpack p (clear leftReg) he' hbody
    exact ⟨t+s,out,by unfold budget; omega,hall,by simpa only [wordFunction,hd] using hout⟩

theorem budget_polynomial (bound : Nat → Nat) (hb : PolynomialBound bound) :
    PolynomialBound (budget bound) :=
  (((PolynomialBound.constant 10).mul PolynomialBound.identity).add
    (PolynomialBound.constant 20)).add hb

def stack {A : Type} (p : Program 6 A) (e : Encoding A) : StackMachine.Machine :=
  StackProgram.compile (program p) (encoding e)

theorem stack_runs {A : Type} (p : Program 6 A) (e : Encoding A) (f : Word → Word → Word)
    (bound : Nat → Nat)
    (hp : ∀L a b, a.length+b.length≤L →
      ∃t out, t≤bound L ∧ Exec p p.start (StackPair.unpacked a b) t (true,out) ∧ out 0=f a b)
    (w : Word) :
    ∃t out, t≤budget bound w.length ∧
      StackMachine.runInput (stack p e) t w=some (true,out) ∧ out 0=wordFunction f w := by
  obtain ⟨t,out,ht,he,ho⟩ := program_runs p f bound hp w
  exact ⟨t,out,ht,compile_exec (encoding e) he,ho⟩

def machine {A : Type} (p : Program 6 A) (e : Encoding A) : Machine := StackCompile.compile (stack p e)

def registeredBudget {A : Type} (p : Program 6 A) (e : Encoding A) (bound : Nat → Nat) (L : Nat) :=
  StackCompile.budget (stack p e) L (budget bound L)

theorem machine_runs {A : Type} (p : Program 6 A) (e : Encoding A) (f : Word → Word → Word)
    (bound : Nat → Nat)
    (hp : ∀L a b, a.length+b.length≤L →
      ∃t out, t≤bound L ∧ Exec p p.start (StackPair.unpacked a b) t (true,out) ∧ out 0=f a b)
    (w : Word) :
    ∃t tape, t≤registeredBudget p e bound w.length ∧
      runInput (machine p e) t w=some (true,tape) ∧ tape.output=wordFunction f w := by
  obtain ⟨t,out,ht,he,ho⟩ := stack_runs p e f bound hp w
  obtain ⟨s,tape,hs,hr,hout⟩ := StackCompile.simulate (stack p e) t w (true,out) he
  exact ⟨s,tape,Nat.le_trans hs (StackCompile.budget_mono (stack p e) w.length ht),hr,hout.trans ho⟩

theorem registeredBudget_polynomial {A : Type} (p : Program 6 A) (e : Encoding A)
    (bound : Nat → Nat) (hb : PolynomialBound bound) : PolynomialBound (registeredBudget p e bound) :=
  StackCompile.polynomialBound_budget (stack p e) (budget bound) (budget_polynomial bound hb)

theorem machine_polynomial {A : Type} (p : Program 6 A) (e : Encoding A) (f : Word → Word → Word)
    (bound : Nat → Nat) (hb : PolynomialBound bound)
    (hp : ∀L a b, a.length+b.length≤L →
      ∃t out, t≤bound L ∧ Exec p p.start (StackPair.unpacked a b) t (true,out) ∧ out 0=f a b) :
    PolynomialTimeMachine (machine p e) := by
  apply StackCompile.polynomialTimeMachine_of_stack (stack p e) (budget bound) (budget_polynomial bound hb)
  intro w
  obtain ⟨t,out,ht,he,_⟩ := stack_runs p e f bound hp w
  exact ⟨t,true,out,ht,he⟩

theorem wordFunction_polyTime {A : Type} (p : Program 6 A) (e : Encoding A) (f : Word → Word → Word)
    (bound : Nat → Nat) (hb : PolynomialBound bound)
    (hp : ∀L a b, a.length+b.length≤L →
      ∃t out, t≤bound L ∧ Exec p p.start (StackPair.unpacked a b) t (true,out) ∧ out 0=f a b) :
    PolyTime (wordFunction f) := by
  obtain ⟨c,k,hbound⟩ := registeredBudget_polynomial p e bound hb
  refine ⟨machine p e,c,k,?_⟩
  intro w
  obtain ⟨t,tape,ht,he,ho⟩ := machine_runs p e f bound hp w
  exact ⟨t,tape,Nat.le_trans ht (hbound w.length),he,ho⟩

end ConvexUnfolding.TargetRuntime.BinaryArithmetic.PairArithmetic
