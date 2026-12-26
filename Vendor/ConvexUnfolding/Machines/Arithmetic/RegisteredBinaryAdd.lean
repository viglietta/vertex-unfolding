module

public import ConvexUnfolding.Machines.Arithmetic.BinaryAdd
public import Complexity.StackPair
public import Complexity.StackThreeSAT
public import Complexity.StackCompile

/-!
# Registered polynomial-time binary addition

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The actual registered single-tape machine decodes the existing paired-word
framing, performs direct finite-control binary addition and writes the result.
Malformed pair words return the empty output. The word-level function and
every-word runtime are proved through the existing concrete compiler.
-/

@[expose] public section

namespace ConvexUnfolding.TargetRuntime.BinaryArithmetic

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (Registers set)

/-- Total word transformation: only the framing length is unary; the
arbitrarily large numerical operands themselves remain binary words. -/
def addWord (w : Word) : Word :=
  match StackPair.decodePair w with
  | none => []
  | some (a,b) => add a b

@[simp] theorem addWord_pair (a b : Word) : addWord (pairWords a b)=add a b := by
  simp [addWord]

theorem addWord_pair_value (a b : Word) :
    value (addWord (pairWords a b))=value a+value b := by
  rw [addWord_pair,add_value]

/-- All operand parsing, successful arithmetic and malformed-input cleanup
are actual finite instruction graphs. -/
def addition := StackThreeSAT.branchResult StackPair.unpack addProgram (clear leftReg)

def additionEncoding := StackPair.unpackEncoding.sum (addProgramEncoding.sum Encoding.bool)

def additionBudget (L : Nat) : Nat := 10*L+20

theorem initial_lengths (w : Word) :
    ∀j, (StackPair.initial w j).length≤w.length := by
  intro j
  by_cases hj : j=StackPair.input <;> simp [StackPair.initial,hj]

/-- Total exact execution on every input word, with a linear stack
instruction budget and a literal result in register zero. -/
theorem addition_runs (w : Word) :
    ∃time out, time≤additionBudget w.length ∧
      Exec addition addition.start (StackPair.initial w) time (true,out) ∧
      out 0=addWord w := by
  obtain ⟨time,middle,ht,he,hs⟩ := StackPair.unpack_runs w
  cases hd : StackPair.decodePair w with
  | none =>
    have hf : Exec StackPair.unpack StackPair.unpack.start (StackPair.initial w)
        time (false,middle) := by simpa only [hd,Option.isSome_none] using he
    have hlen := StackThreeSAT.exec_length_le _ StackPair.unpackEncoding hf w.length
      (initial_lengths w) leftReg
    change (middle leftReg).length≤w.length+time at hlen
    have hc := exec_clear leftReg middle
    have hall := StackThreeSAT.exec_branchResult_false StackPair.unpack addProgram
      (clear leftReg) hf hc
    refine ⟨time+((middle leftReg).length+2),set middle leftReg [],?_,hall,?_⟩
    · unfold additionBudget
      omega
    · simp [addWord,hd]
  | some pair =>
    rcases pair with ⟨a,b⟩
    have hmid := hs a b hd
    subst middle
    have hp : Exec StackPair.unpack StackPair.unpack.start (StackPair.initial w)
        time (true,StackPair.unpacked a b) := by simpa only [hd,Option.isSome_some] using he
    obtain ⟨ticks,hbound,hadd⟩ := addProgram_runs a b (StackPair.unpacked a b)
      (by simp [StackPair.unpacked,StackPair.input])
      (by simp [StackPair.unpacked,StackPair.input,StackPair.certificate])
      (by simp [StackPair.unpacked,StackPair.input,StackPair.certificate])
    have hw := (StackPair.decodePair_eq_some_iff w a b).mp hd
    have hsize : a.length+b.length≤w.length := by
      rw [hw]
      simp [pairWords]
      omega
    have hall := StackThreeSAT.exec_branchResult_true StackPair.unpack addProgram
      (clear leftReg) hp hadd
    refine ⟨time+ticks,addResult (StackPair.unpacked a b) a b,?_,hall,?_⟩
    · unfold additionBudget
      omega
    · simp [addResult,addWord,hd]

theorem additionBudget_polynomial : PolynomialBound additionBudget :=
  ((PolynomialBound.constant 10).mul PolynomialBound.identity).add (PolynomialBound.constant 20)

def additionStack : StackMachine.Machine := StackProgram.compile addition additionEncoding

theorem additionStack_runs (w : Word) :
    ∃time out, time≤additionBudget w.length ∧
      StackMachine.runInput additionStack time w=some (true,out) ∧ out 0=addWord w := by
  obtain ⟨time,out,ht,he,ho⟩ := addition_runs w
  exact ⟨time,out,ht,compile_exec additionEncoding he,ho⟩

/-- The concrete single-tape machine, using the established instruction
compiler rather than a semantic oracle instruction. -/
def additionMachine : Machine := StackCompile.compile additionStack

def additionRegisteredBudget (L : Nat) : Nat :=
  StackCompile.budget additionStack L (additionBudget L)

theorem additionRegisteredBudget_polynomial : PolynomialBound additionRegisteredBudget :=
  StackCompile.polynomialBound_budget additionStack additionBudget additionBudget_polynomial

/-- Physical single-tape result and a proved polynomial clock on all
binary inputs, including malformed framing. -/
theorem additionMachine_runs (w : Word) :
    ∃time tape, time≤additionRegisteredBudget w.length ∧
      runInput additionMachine time w=some (true,tape) ∧ tape.output=addWord w := by
  obtain ⟨time,out,ht,he,ho⟩ := additionStack_runs w
  obtain ⟨steps,tape,hs,hr,hout⟩ := StackCompile.simulate additionStack time w (true,out) he
  exact ⟨steps,tape,Nat.le_trans hs (StackCompile.budget_mono additionStack w.length ht),
    hr,hout.trans ho⟩

theorem additionMachine_polynomialTime : PolynomialTimeMachine additionMachine := by
  apply StackCompile.polynomialTimeMachine_of_stack additionStack additionBudget additionBudget_polynomial
  intro w
  obtain ⟨time,out,ht,he,_⟩ := additionStack_runs w
  exact ⟨time,true,out,ht,he⟩

/-- Binary natural addition belongs to the unchanged registered word
function class `Complexity.PolyTime`. -/
theorem addWord_polyTime : PolyTime addWord := by
  obtain ⟨c,k,hbound⟩ := additionRegisteredBudget_polynomial
  refine ⟨additionMachine,c,k,?_⟩
  intro w
  obtain ⟨time,tape,ht,he,ho⟩ := additionMachine_runs w
  exact ⟨time,tape,Nat.le_trans ht (hbound w.length),he,ho⟩

/-- On every pair of finite binary representations the actual registered
machine writes their integer sum, with no operand-magnitude promise. -/
theorem additionMachine_adds (a b : Word) :
    ∃time tape, time≤additionRegisteredBudget (pairWords a b).length ∧
      runInput additionMachine time (pairWords a b)=some (true,tape) ∧
      value tape.output=value a+value b ∧ tape.output.length≤a.length+b.length+1 := by
  obtain ⟨time,tape,ht,he,ho⟩ := additionMachine_runs (pairWords a b)
  rw [addWord_pair] at ho
  exact ⟨time,tape,ht,he,by rw [ho,add_value],by rw [ho]; exact add_length a b⟩

end ConvexUnfolding.TargetRuntime.BinaryArithmetic
