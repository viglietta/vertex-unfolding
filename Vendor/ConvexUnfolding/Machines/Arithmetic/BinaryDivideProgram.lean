module

public import ConvexUnfolding.Machines.Arithmetic.BinaryPairOutput
public import ConvexUnfolding.Machines.Arithmetic.RegisteredPairArithmetic

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Total long division assembled from the counted zero check, reversal,
single-subtraction bit loop and quotient/remainder framing. The zero-divisor
branch returns quotient zero and the original dividend as remainder.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryArithmetic.Division

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (set)

def zeroCalculation := seq (transfer sourceReg scanReg) (transfer scanReg remainderReg)
def zeroCalculationEncoding := (Encoding.fin 3).sum (Encoding.fin 3)
def positiveCalculation := seq (transfer sourceReg scanReg) divisionLoop
def positiveCalculationEncoding := (Encoding.fin 3).sum divideBodyEncoding
def calculation := StackThreeSAT.branchResult zeroCheck zeroCalculation positiveCalculation
def calculationEncoding := zeroCheckEncoding.sum
  (zeroCalculationEncoding.sum positiveCalculationEncoding)

def calculationBound (L : Nat) := L*divisionStepBudget L+8*L+12

/-- The actual two branches implement the same total binary quotient and
remainder operation. The semantic words and their lengths are established
before the output framing phase. -/
theorem calculation_runs (L : Nat) (a d : Word) (hlen : a.length+d.length≤L) :
    ∃t out, t≤calculationBound L ∧
      Exec calculation calculation.start (StackPair.unpacked a d) t (true,out) ∧
      Clean out ∧ out quotientReg=(divide a d).1 ∧ out remainderReg=(divide a d).2 ∧
      (out quotientReg).length≤L ∧ (out remainderReg).length≤L ∧
      out divisorReg=d ∧ out scanReg=[] := by
  let r := StackPair.unpacked a d
  let m := set (set r sourceReg []) scanReg a.reverse
  have hzero := zeroCheck_runs r
    (by simp [r,StackPair.unpacked,StackPair.input,StackPair.certificate])
    (by simp [r,StackPair.unpacked,StackPair.input,StackPair.certificate])
  have hzero' : Exec zeroCheck zeroCheck.start r (6*d.length+8) (wordZero d,r) := by
    simpa [r,StackPair.unpacked,StackPair.input,StackPair.certificate] using hzero
  have htransfer := exec_transfer sourceReg scanReg (by decide) r
  have htransfer' : Exec (transfer sourceReg scanReg) 0 r (2*a.length+2) (true,m) := by
    simpa [m,r,StackPair.unpacked,StackPair.input,StackPair.certificate] using htransfer
  cases hz : wordZero d with
  | false =>
    have hc : Clean m := by simp [Clean,m,r,StackPair.unpacked,StackPair.input,StackPair.certificate]
    have hb : ScanBounded L m := by
      simp [ScanBounded,m,r,StackPair.unpacked,StackPair.input,StackPair.certificate]
      omega
    obtain ⟨t,ht,he⟩ := divisionLoop_runs L m hc hb
    have ht' : t≤a.length*divisionStepBudget L+2 := by simpa [m] using ht
    have hpos := exec_seq (transfer sourceReg scanReg) divisionLoop htransfer' he
    have hzeroFalse : Exec zeroCheck zeroCheck.start r (6*d.length+8) (false,r) := by
      simpa only [hz] using hzero'
    have hall := StackThreeSAT.exec_branchResult_false zeroCheck zeroCalculation
      positiveCalculation hzeroFalse hpos
    have hlenout := scanFinish_lengths L m hb
    have hmono := Nat.mul_le_mul_right (divisionStepBudget L) (show a.length≤L by omega)
    refine ⟨6*d.length+8+(2*a.length+2+t),scanFinish m,?_,hall,
      scanFinish_clean m hc,?_,?_,hlenout.1,hlenout.2,?_,?_⟩
    · unfold calculationBound
      omega
    · simp [scanFinish,m,r,StackPair.unpacked,StackPair.input,StackPair.certificate,divide,hz]
    · simp [scanFinish,m,r,StackPair.unpacked,StackPair.input,StackPair.certificate,divide,hz]
    · simp [scanFinish,m,r,StackPair.unpacked,StackPair.input,StackPair.certificate]
    · simp [scanFinish]
  | true =>
    let out := set (set m scanReg []) remainderReg a
    have hsecond := exec_transfer scanReg remainderReg (by decide) m
    have hsecond' : Exec (transfer scanReg remainderReg) 0 m
        (2*a.length+2) (true,out) := by
      simpa [out,m,r,StackPair.unpacked,StackPair.input,StackPair.certificate] using hsecond
    have hcalc := exec_seq (transfer sourceReg scanReg) (transfer scanReg remainderReg)
      htransfer' hsecond'
    have hzeroTrue : Exec zeroCheck zeroCheck.start r (6*d.length+8) (true,r) := by
      simpa only [hz] using hzero'
    have hall := StackThreeSAT.exec_branchResult_true zeroCheck zeroCalculation
      positiveCalculation hzeroTrue hcalc
    refine ⟨6*d.length+8+(2*a.length+2+(2*a.length+2)),out,?_,hall,?_,?_,?_,?_,?_,?_,?_⟩
    · unfold calculationBound
      omega
    · simp [Clean,out,m,r,StackPair.unpacked,StackPair.input,StackPair.certificate]
    · simp [out,m,r,StackPair.unpacked,StackPair.input,StackPair.certificate,divide,hz]
    · simp [out,divide,hz]
    · simp [out,m,r,StackPair.unpacked,StackPair.input,StackPair.certificate]
    · simpa [out] using (show a.length≤L by omega)
    · simp [out,m,r,StackPair.unpacked,StackPair.input,StackPair.certificate]
    · simp [out,m]

def divisionProgram := seq calculation pack
def divisionProgramEncoding := calculationEncoding.sum packEncoding
def divisionBound (L : Nat) := L*divisionStepBudget L+24*L+32
def divisionPair (a d : Word) := pairWords (divide a d).1 (divide a d).2

/-- The complete finite program outputs the registered pair encoding of
the binary quotient and remainder, with an unconditional quadratic bound. -/
theorem division_unpacked (L : Nat) (a d : Word) (hlen : a.length+d.length≤L) :
    ∃t out, t≤divisionBound L ∧
      Exec divisionProgram divisionProgram.start (StackPair.unpacked a d) t (true,out) ∧
      out 0=divisionPair a d := by
  obtain ⟨t,m,ht,he,hclean,hq,hr,hlq,hlr,_,_⟩ := calculation_runs L a d hlen
  obtain ⟨out,hpack,hout⟩ := pack_runs m hclean
  have hall := exec_seq calculation pack he hpack
  refine ⟨t+(11*(m quotientReg).length+5*(m remainderReg).length+20),out,?_,hall,?_⟩
  · unfold divisionBound calculationBound at *
    omega
  · change out sourceReg=divisionPair a d
    rw [hout,hq,hr]
    rfl

end ConvexUnfolding.TargetRuntime.BinaryArithmetic.Division
