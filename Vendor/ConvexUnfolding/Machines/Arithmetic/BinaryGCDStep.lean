module

public import ConvexUnfolding.Machines.Arithmetic.BinaryGCDRegisters

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

One concrete Euclidean iteration. A real bit scan decides whether the
divisor is zero. The positive branch runs long division, trims the
remainder and restores the next operand pair. The zero branch trims the
result and terminates. Every branch has a quadratic instruction budget.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryArithmetic.GCD

open Complexity Complexity.StackProgram Complexity.StackWords Division
open Complexity.StackMachine (set)

def finish := seq (trimProgram (k:=6) sourceReg firstCopyReg) (stop 6 false)
def finishEncoding := trimProgramEncoding.sum Encoding.unit
def advance := seq calculation restore
def advanceEncoding := calculationEncoding.sum restoreEncoding
def body := StackThreeSAT.branchResult zeroCheck finish advance
def bodyEncoding := zeroCheckEncoding.sum (finishEncoding.sum advanceEncoding)
def stepBudget (B : Nat) := calculationBound (2*B)+28*B+24

theorem finish_runs (a d : Word) :
    ∃t, t≤6*a.length+7 ∧
      Exec finish finish.start (StackPair.unpacked a d) t
        (false,set (StackPair.unpacked a d) sourceReg (trim a)) := by
  obtain ⟨t,ht,he⟩ := trimProgram_runs (k:=6) sourceReg firstCopyReg (by decide)
    (StackPair.unpacked a d)
    (by simp [StackPair.unpacked,StackPair.input,StackPair.certificate])
  have he' : Exec (trimProgram sourceReg firstCopyReg) (trimProgram sourceReg firstCopyReg).start
      (StackPair.unpacked a d) t (true,set (StackPair.unpacked a d) sourceReg (trim a)) := by
    simpa [StackPair.unpacked,StackPair.input] using he
  have ht' : t≤6*a.length+6 := by simpa [StackPair.unpacked,StackPair.input] using ht
  exact ⟨t+1,by omega,exec_seq _ _ he' (exec_stop 6 false _)⟩

theorem advance_runs (B : Nat) (a d : Word) (ha : a.length≤B) (hd : d.length≤B)
    (hz : wordZero d=false) :
    ∃t, t≤calculationBound (2*B)+22*B+16 ∧
      Exec advance advance.start (StackPair.unpacked a d) t
        (true,StackPair.unpacked d (trimmedRemainder a d)) := by
  obtain ⟨t,r,ht,he,hc,hq,hr,hlq,hlr,hD,hS⟩ := calculation_runs (2*B) a d (by omega)
  obtain ⟨s,hs,hsRun⟩ := restore_runs r d (divide a d).2 (divide a d).1 hc hD hr hq hS
  have hq' : (divide a d).1.length≤2*B := by rw [←hq]; exact hlq
  have hr' : (divide a d).2.length≤2*B := by rw [←hr]; exact hlr
  have htrim : (trim (divide a d).2).length≤B :=
    Nat.le_trans (trimmedRemainder_length a d hz) hd
  refine ⟨t+s,by omega,?_⟩
  exact exec_seq calculation restore he hsRun

theorem body_zero (B : Nat) (a d : Word) (ha : a.length≤B) (hd : d.length≤B)
    (hz : wordZero d=true) :
    ∃t, t≤stepBudget B ∧ Exec body body.start (StackPair.unpacked a d) t
      (false,set (StackPair.unpacked a d) sourceReg (trim a)) := by
  have hzero := zeroCheck_runs (StackPair.unpacked a d)
    (by simp [StackPair.unpacked,StackPair.input,StackPair.certificate])
    (by simp [StackPair.unpacked,StackPair.input,StackPair.certificate])
  have hzero' : Exec zeroCheck zeroCheck.start (StackPair.unpacked a d)
      (6*d.length+8) (true,StackPair.unpacked a d) := by
    simpa [StackPair.unpacked,StackPair.input,StackPair.certificate,hz] using hzero
  obtain ⟨t,ht,he⟩ := finish_runs a d
  refine ⟨6*d.length+8+t,?_,StackThreeSAT.exec_branchResult_true zeroCheck finish advance hzero' he⟩
  unfold stepBudget calculationBound
  omega

theorem body_positive (B : Nat) (a d : Word) (ha : a.length≤B) (hd : d.length≤B)
    (hz : wordZero d=false) :
    ∃t, t≤stepBudget B ∧ Exec body body.start (StackPair.unpacked a d) t
      (true,StackPair.unpacked d (trimmedRemainder a d)) := by
  have hzero := zeroCheck_runs (StackPair.unpacked a d)
    (by simp [StackPair.unpacked,StackPair.input,StackPair.certificate])
    (by simp [StackPair.unpacked,StackPair.input,StackPair.certificate])
  have hzero' : Exec zeroCheck zeroCheck.start (StackPair.unpacked a d)
      (6*d.length+8) (false,StackPair.unpacked a d) := by
    simpa [StackPair.unpacked,StackPair.input,StackPair.certificate,hz] using hzero
  obtain ⟨t,ht,he⟩ := advance_runs B a d ha hd hz
  refine ⟨6*d.length+8+t,?_,StackThreeSAT.exec_branchResult_false zeroCheck finish advance hzero' he⟩
  unfold stepBudget
  omega

end ConvexUnfolding.TargetRuntime.BinaryArithmetic.GCD
