module

public import ConvexUnfolding.Machines.Arithmetic.BinaryDivideWords
public import ConvexUnfolding.Machines.Arithmetic.BinarySubtract

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Counted binary zero detection for the long-division branch. Padded zero
representations are recognized by examining bits, not by magnitude loops.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryArithmetic.Division

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (set branch)

abbrev sourceReg : Fin 7 := 0
abbrev divisorReg : Fin 7 := 1
abbrev remainderReg : Fin 7 := 2
abbrev quotientReg : Fin 7 := 3
abbrev firstCopyReg : Fin 7 := 4
abbrev scanReg : Fin 7 := 5
abbrev secondCopyReg : Fin 7 := 6
attribute [simp] sourceReg divisorReg remainderReg quotientReg firstCopyReg scanReg secondCopyReg

theorem wordZero_nil : wordZero []=true := by decide +kernel

theorem wordZero_cons (b : Bool) (bs : Word) : wordZero (b::bs)=(!b && wordZero bs) := by
  apply Bool.eq_iff_iff.mpr
  rw [wordZero_correct]
  cases b <;> simp [value,bit,wordZero_correct] <;> omega

def zeroScan : Program 6 (Fin 4) where
  start := 0
  code q := if q=0 then .pop secondCopyReg 1 0 2
    else if q=1 then .halt true
    else if q=2 then .pop secondCopyReg 3 2 2
    else .halt false

theorem zeroDrain_runs (bits : Word) (r : Store) (hb : r secondCopyReg=bits) :
    Exec zeroScan 2 r (bits.length+2) (false,set r secondCopyReg []) := by
  induction bits generalizing r with
  | nil =>
    apply Exec.next (q':=3) (r':=set r secondCopyReg [])
    · simp [StackProgram.step,zeroScan,hb,branch]
    · exact .halt (by simp [StackProgram.step,zeroScan])
  | cons b bs ih =>
    have hnext : StackProgram.step zeroScan 2 r=.inr (2,set r secondCopyReg bs) := by
      cases b <;> simp [StackProgram.step,zeroScan,hb,branch]
    have hh := ih (set r secondCopyReg bs) (by simp)
    simpa [Nat.add_assoc] using Exec.next hnext hh

/-- The scan always consumes exactly its input-length plus two primitive
instructions, and clears the scanned register on both decisions. -/
theorem zeroScan_runs (bits : Word) (r : Store) (hb : r secondCopyReg=bits) :
    Exec zeroScan 0 r (bits.length+2) (wordZero bits,set r secondCopyReg []) := by
  induction bits generalizing r with
  | nil =>
    rw [wordZero_nil]
    apply Exec.next (q':=1) (r':=set r secondCopyReg [])
    · simp [StackProgram.step,zeroScan,hb,branch]
    · exact .halt (by simp [StackProgram.step,zeroScan])
  | cons b bs ih =>
    cases b
    · have hnext : StackProgram.step zeroScan 0 r=.inr (0,set r secondCopyReg bs) := by
        simp [StackProgram.step,zeroScan,hb,branch]
      have hh := ih (set r secondCopyReg bs) (by simp)
      simpa [wordZero_cons,Nat.add_assoc] using Exec.next hnext hh
    · have hnext : StackProgram.step zeroScan 0 r=.inr (2,set r secondCopyReg bs) := by
        simp [StackProgram.step,zeroScan,hb,branch]
      have hh := zeroDrain_runs bs (set r secondCopyReg bs) (by simp)
      simpa [wordZero_cons,Nat.add_assoc] using Exec.next hnext hh

def zeroCheck := seq (copy divisorReg secondCopyReg firstCopyReg) zeroScan
def zeroCheckEncoding := copyMapEncoding.sum (Encoding.fin 3)

/-- Check the binary divisor while preserving the entire incoming store.
Both scratch registers are restored, with an exact linear instruction count. -/
theorem zeroCheck_runs (r : Store) (hf : r firstCopyReg=[]) (hs : r secondCopyReg=[]) :
    Exec zeroCheck zeroCheck.start r (6*(r divisorReg).length+8) (wordZero (r divisorReg),r) := by
  have hc := exec_copy divisorReg secondCopyReg firstCopyReg (by decide) (by decide) (by decide) r hf
  have hz := zeroScan_runs (r divisorReg) (set r secondCopyReg (r divisorReg)) (by simp)
  have he := exec_seq (copy divisorReg secondCopyReg firstCopyReg) zeroScan hc hz
  have hh : set r secondCopyReg []=r := by rw [←hs]; exact set_unchanged _ _
  have ht : (r secondCopyReg).length+5*(r divisorReg).length+6+((r divisorReg).length+2)=
      6*(r divisorReg).length+8 := by rw [hs]; simp; omega
  rw [ht,set_overwrite,hh] at he
  exact he

end ConvexUnfolding.TargetRuntime.BinaryArithmetic.Division
