module

public import ConvexUnfolding.Machines.Arithmetic.BinaryMultiply
public import ConvexUnfolding.Machines.Arithmetic.RegisteredBinaryAdd

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Total registered binary multiplication, including malformed paired inputs.
The stack instruction budget is an explicit cubic polynomial in word length;
the established concrete compiler supplies the actual single-tape clock.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryArithmetic

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (set)

def multiplyWord (w : Word) : Word :=
  match StackPair.decodePair w with
  | none => []
  | some (a,b) => multiply a b

@[simp] theorem multiplyWord_pair (a b : Word) :
    multiplyWord (pairWords a b)=multiply a b := by simp [multiplyWord]

theorem multiplyWord_pair_value (a b : Word) :
    value (multiplyWord (pairWords a b))=value a*value b := by
  rw [multiplyWord_pair,multiply_value]

def multiplication := StackThreeSAT.branchResult StackPair.unpack multiplyProgram (clear leftReg)
def multiplicationEncoding := StackPair.unpackEncoding.sum (multiplyProgramEncoding.sum Encoding.bool)

/-- The allowance includes decoding and malformed-input cleanup as well
as all copying, shifting, binary addition and final output restoration. -/
def multiplicationBudget (L : Nat) : Nat :=
  10*L+20+L*multiplyStepBudget L (L*(L+1))+L+5*(L*(L+1))+8

theorem multiplicationBudget_expanded (L : Nat) :
    multiplicationBudget L=9*L^3+28*L^2+43*L+28 := by
  unfold multiplicationBudget multiplyStepBudget
  simp only [Nat.pow_succ,Nat.pow_zero]
  grind

theorem unpacked_multiply_clean (a b : Word) : MultiplyClean (StackPair.unpacked a b) := by
  simp [MultiplyClean,StackPair.unpacked,StackPair.input,StackPair.certificate]

theorem unpacked_multiply_bounded (a b : Word) (L : Nat) (hlen : a.length+b.length≤L) :
    MultiplyBounded L (L*(L+1)) (StackPair.unpacked a b) := by
  have hb : b.length≤L := by omega
  have hh := Nat.mul_le_mul_right (L+1) hb
  simpa [MultiplyBounded,StackPair.unpacked,StackPair.input,StackPair.certificate]
    using And.intro hlen hh

/-- Every binary input word reaches a concrete successful output within
the proved cubic primitive-stack-instruction clock. -/
theorem multiplication_runs (w : Word) :
    ∃time out, time≤multiplicationBudget w.length ∧
      Exec multiplication multiplication.start (StackPair.initial w) time (true,out) ∧
      out 0=multiplyWord w := by
  obtain ⟨time,middle,ht,he,hs⟩ := StackPair.unpack_runs w
  cases hd : StackPair.decodePair w with
  | none =>
    have hf : Exec StackPair.unpack StackPair.unpack.start (StackPair.initial w)
        time (false,middle) := by simpa only [hd,Option.isSome_none] using he
    have hlen := StackThreeSAT.exec_length_le _ StackPair.unpackEncoding hf w.length
      (initial_lengths w) leftReg
    change (middle leftReg).length≤w.length+time at hlen
    have hall := StackThreeSAT.exec_branchResult_false StackPair.unpack multiplyProgram
      (clear leftReg) hf (exec_clear leftReg middle)
    refine ⟨time+((middle leftReg).length+2),set middle leftReg [],?_,hall,?_⟩
    · unfold multiplicationBudget
      omega
    · simp [multiplyWord,hd]
  | some pair =>
    rcases pair with ⟨a,b⟩
    have hmid := hs a b hd
    subst middle
    have hp : Exec StackPair.unpack StackPair.unpack.start (StackPair.initial w)
        time (true,StackPair.unpacked a b) := by simpa only [hd,Option.isSome_some] using he
    have hw := (StackPair.decodePair_eq_some_iff w a b).mp hd
    have hsize : a.length+b.length≤w.length := by
      rw [hw]
      simp [pairWords]
      omega
    obtain ⟨ticks,hbound,hmul⟩ := multiplyProgram_runs w.length (w.length*(w.length+1))
      (StackPair.unpacked a b) (unpacked_multiply_clean a b) (unpacked_multiply_bounded a b _ hsize)
    have hbound' : ticks≤b.length*multiplyStepBudget w.length (w.length*(w.length+1))+
        w.length+5*(w.length*(w.length+1))+8 := by
      simpa [StackPair.unpacked,StackPair.input,StackPair.certificate] using hbound
    have hb : b.length≤w.length := by omega
    have hm := Nat.mul_le_mul_right (multiplyStepBudget w.length (w.length*(w.length+1))) hb
    have hall := StackThreeSAT.exec_branchResult_true StackPair.unpack multiplyProgram
      (clear leftReg) hp hmul
    refine ⟨time+ticks,multiplyResult (StackPair.unpacked a b),?_,hall,?_⟩
    · unfold multiplicationBudget
      omega
    · simp [multiplyResult,multiplyWord,hd,multiply,StackPair.unpacked,StackPair.input,
        StackPair.certificate]

theorem multiplicationBudget_polynomial : PolynomialBound multiplicationBudget := by
  have hc : PolynomialBound (fun L => L*(L+1)) :=
    PolynomialBound.identity.mul (PolynomialBound.identity.add (PolynomialBound.constant 1))
  have hs : PolynomialBound (fun L => multiplyStepBudget L (L*(L+1))) :=
    (((PolynomialBound.constant 14).mul PolynomialBound.identity).add
      ((PolynomialBound.constant 9).mul hc)).add (PolynomialBound.constant 27)
  exact (((((PolynomialBound.constant 10).mul PolynomialBound.identity).add
    (PolynomialBound.constant 20)).add (PolynomialBound.identity.mul hs)).add
    PolynomialBound.identity).add ((PolynomialBound.constant 5).mul hc) |>.add (PolynomialBound.constant 8)

def multiplicationStack : StackMachine.Machine := StackProgram.compile multiplication multiplicationEncoding

theorem multiplicationStack_runs (w : Word) :
    ∃time out, time≤multiplicationBudget w.length ∧
      StackMachine.runInput multiplicationStack time w=some (true,out) ∧ out 0=multiplyWord w := by
  obtain ⟨time,out,ht,he,ho⟩ := multiplication_runs w
  exact ⟨time,out,ht,compile_exec multiplicationEncoding he,ho⟩

def multiplicationMachine : Machine := StackCompile.compile multiplicationStack
def multiplicationRegisteredBudget (L : Nat) : Nat :=
  StackCompile.budget multiplicationStack L (multiplicationBudget L)

theorem multiplicationRegisteredBudget_polynomial : PolynomialBound multiplicationRegisteredBudget :=
  StackCompile.polynomialBound_budget multiplicationStack multiplicationBudget multiplicationBudget_polynomial

/-- Actual single-tape output and a polynomial clock, on all words. -/
theorem multiplicationMachine_runs (w : Word) :
    ∃time tape, time≤multiplicationRegisteredBudget w.length ∧
      runInput multiplicationMachine time w=some (true,tape) ∧ tape.output=multiplyWord w := by
  obtain ⟨time,out,ht,he,ho⟩ := multiplicationStack_runs w
  obtain ⟨steps,tape,hs,hr,hout⟩ := StackCompile.simulate multiplicationStack time w (true,out) he
  exact ⟨steps,tape,Nat.le_trans hs (StackCompile.budget_mono multiplicationStack w.length ht),
    hr,hout.trans ho⟩

theorem multiplicationMachine_polynomialTime : PolynomialTimeMachine multiplicationMachine := by
  apply StackCompile.polynomialTimeMachine_of_stack multiplicationStack multiplicationBudget
    multiplicationBudget_polynomial
  intro w
  obtain ⟨time,out,ht,he,_⟩ := multiplicationStack_runs w
  exact ⟨time,true,out,ht,he⟩

/-- Direct binary multiplication in the unchanged registered `PolyTime`
class, with no correctness or runtime fields supplied as premises. -/
theorem multiplyWord_polyTime : PolyTime multiplyWord := by
  obtain ⟨c,k,hbound⟩ := multiplicationRegisteredBudget_polynomial
  refine ⟨multiplicationMachine,c,k,?_⟩
  intro w
  obtain ⟨time,tape,ht,he,ho⟩ := multiplicationMachine_runs w
  exact ⟨time,tape,Nat.le_trans ht (hbound w.length),he,ho⟩

theorem multiplicationMachine_multiplies (a b : Word) :
    ∃time tape, time≤multiplicationRegisteredBudget (pairWords a b).length ∧
      runInput multiplicationMachine time (pairWords a b)=some (true,tape) ∧
      value tape.output=value a*value b ∧
      tape.output.length≤b.length*(a.length+b.length+1) := by
  obtain ⟨time,tape,ht,he,ho⟩ := multiplicationMachine_runs (pairWords a b)
  rw [multiplyWord_pair] at ho
  exact ⟨time,tape,ht,he,by rw [ho,multiply_value],by rw [ho]; exact multiply_length a b⟩

end ConvexUnfolding.TargetRuntime.BinaryArithmetic
