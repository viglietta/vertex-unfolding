module

public import ConvexUnfolding.Machines.Arithmetic.RegisteredBinaryDivide
public import ConvexUnfolding.Machines.Arithmetic.RegisteredBinaryTrim

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Actual quotient-only binary transducer. The existing long-division program
is followed by two counted transfers and canonical high-zero trimming.
Malformed pairs and zero divisors have total, explicit output semantics.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryArithmetic

open Complexity Complexity.StackProgram Complexity.StackWords Division
open Complexity.StackMachine (set)

/-- Canonical little-endian quotient, including the zero-divisor case. -/
def quotient (a d : Word) : Word := trim (divide a d).1

theorem quotient_value (a d : Word) : value (quotient a d)=value a/value d := by
  rw [quotient,trim_value]
  exact (divide_value a d).1

theorem quotient_canonical (a d : Word) : Canonical (quotient a d) := trim_canonical _

theorem quotient_length (a d : Word) : (quotient a d).length≤a.length+d.length :=
  Nat.le_trans (trim_length _) (divide_lengths a d).1

namespace Quotient

def move := seq (transfer quotientReg firstCopyReg) (transfer firstCopyReg sourceReg)
def moveEncoding := (Encoding.fin 3).sum (Encoding.fin 3)

theorem move_runs (r : Store) (hc : Clean r) :
    ∃out, Exec move move.start r (4*(r quotientReg).length+4) (true,out) ∧
      out sourceReg=r quotientReg ∧ out firstCopyReg=[] := by
  let mid := set (set r quotientReg []) firstCopyReg (r quotientReg).reverse
  let out := set (set mid firstCopyReg []) sourceReg (r quotientReg)
  have h1 := exec_transfer quotientReg firstCopyReg (by decide) r
  have h1' : Exec (transfer quotientReg firstCopyReg) 0 r
      (2*(r quotientReg).length+2) (true,mid) := by
    simpa [mid,hc.2.1] using h1
  have h2 := exec_transfer firstCopyReg sourceReg (by decide) mid
  have h2' : Exec (transfer firstCopyReg sourceReg) 0 mid
      (2*(r quotientReg).length+2) (true,out) := by
    simpa [out,mid,hc.1] using h2
  have hall := exec_seq _ _ h1' h2'
  have ht : 2*(r quotientReg).length+2+(2*(r quotientReg).length+2)=
      4*(r quotientReg).length+4 := by omega
  rw [ht] at hall
  exact ⟨out,hall,by simp [out],by simp [out]⟩

def program := seq calculation (seq move trimming)
def programEncoding := calculationEncoding.sum (moveEncoding.sum trimProgramEncoding)
def bound (L : Nat) := L*divisionStepBudget L+18*L+22

theorem program_runs (L : Nat) (a d : Word) (hlen : a.length+d.length≤L) :
    ∃t out, t≤bound L ∧
      Exec program program.start (StackPair.unpacked a d) t (true,out) ∧
      out 0=quotient a d := by
  obtain ⟨t,r,ht,hcalc,hclean,hq,hr,hlq,hlr,_,_⟩ := calculation_runs L a d hlen
  obtain ⟨mid,hmove,hmq,hmc⟩ := move_runs r hclean
  obtain ⟨s,hs,htrim⟩ := trimProgram_runs sourceReg firstCopyReg (by decide) mid hmc
  have hs' : s≤6*(r quotientReg).length+6 := by simpa [hmq] using hs
  have htrim' : Exec trimming trimming.start mid s
      (true,set mid sourceReg (trim (r quotientReg))) := by simpa [trimming,hmq] using htrim
  refine ⟨t+(4*(r quotientReg).length+4+s),set mid sourceReg (trim (r quotientReg)),?_,
    exec_seq _ _ hcalc (exec_seq _ _ hmove htrim'),?_⟩
  · unfold bound calculationBound at *
    omega
  · simp [quotient,hq]

theorem bound_polynomial : PolynomialBound bound :=
  ((PolynomialBound.identity.mul
    (((PolynomialBound.constant 21).mul PolynomialBound.identity).add
      (PolynomialBound.constant 26))).add
    ((PolynomialBound.constant 18).mul PolynomialBound.identity)).add
    (PolynomialBound.constant 22)

theorem stackBudget_expanded (L : Nat) : PairArithmetic.budget bound L=21*L*L+54*L+42 := by
  simp only [PairArithmetic.budget,bound,divisionStepBudget]
  grind

def machine : Machine := PairArithmetic.machine program programEncoding
def registeredBudget := PairArithmetic.registeredBudget program programEncoding bound

end Quotient

def quotientWord : Word → Word := PairArithmetic.wordFunction quotient

theorem quotientWord_polyTime : PolyTime quotientWord :=
  PairArithmetic.wordFunction_polyTime Quotient.program Quotient.programEncoding quotient Quotient.bound
    Quotient.bound_polynomial Quotient.program_runs

theorem quotientMachine_runs (w : Word) :
    ∃t tape, t≤Quotient.registeredBudget w.length ∧
      runInput Quotient.machine t w=some (true,tape) ∧ tape.output=quotientWord w :=
  PairArithmetic.machine_runs Quotient.program Quotient.programEncoding quotient Quotient.bound
    Quotient.program_runs w

theorem quotientMachine_polynomialTime : PolynomialTimeMachine Quotient.machine :=
  PairArithmetic.machine_polynomial Quotient.program Quotient.programEncoding quotient Quotient.bound
    Quotient.bound_polynomial Quotient.program_runs

@[simp] theorem quotientWord_pair (a d : Word) : quotientWord (pairWords a d)=quotient a d := by
  simp [quotientWord]

theorem quotientWord_malformed (w : Word) (h : StackPair.decodePair w=none) : quotientWord w=[] := by
  simp [quotientWord,PairArithmetic.wordFunction,h]

theorem quotientWord_canonical (w : Word) : Canonical (quotientWord w) := by
  cases hp : StackPair.decodePair w with
  | none => simp [quotientWord,PairArithmetic.wordFunction,hp,Canonical]
  | some pair =>
    rcases pair with ⟨a,d⟩
    simpa [quotientWord,PairArithmetic.wordFunction,hp] using quotient_canonical a d

/-- A positive, explicitly supplied binary factor can be removed by the
actual polynomial-time transducer, with canonical numeric output. -/
theorem quotientWord_exact_factor (a d : Word) (n : Nat)
    (hd : 0<value d) (ha : value a=value d*n) :
    value (quotientWord (pairWords a d))=n := by
  rw [quotientWord_pair,quotient_value,ha,Nat.mul_div_right _ hd]

/-- Registered physical recovery includes the zero-count case `n=0`. -/
theorem quotientMachine_exact_factor (a d : Word) (n : Nat)
    (hd : 0<value d) (ha : value a=value d*n) :
    ∃t tape, t≤Quotient.registeredBudget (pairWords a d).length ∧
      runInput Quotient.machine t (pairWords a d)=some (true,tape) ∧
      value tape.output=n ∧ Canonical tape.output ∧ tape.output.length≤a.length+d.length := by
  obtain ⟨t,tape,ht,he,ho⟩ := quotientMachine_runs (pairWords a d)
  refine ⟨t,tape,ht,he,?_,?_,?_⟩
  · rw [ho]
    exact quotientWord_exact_factor a d n hd ha
  · rw [ho]
    exact quotientWord_canonical _
  · rw [ho,quotientWord_pair]
    exact quotient_length a d

end ConvexUnfolding.TargetRuntime.BinaryArithmetic
