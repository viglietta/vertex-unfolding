module

public import ConvexUnfolding.Machines.Arithmetic.BinaryMultiplyWords
public import ConvexUnfolding.Machines.Arithmetic.BinaryAddRegisters

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

An actual finite stack program for direct binary multiplication. Every
multiplier bit is consumed once. Copies, binary additions and shifts all
have counted primitive-instruction proofs. The accumulator capacity is
derived from bit lengths and remains polynomial even with redundant zeros.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryArithmetic

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (set)

def MultiplyClean (r : Store) : Prop :=
  r copyReg=[] ∧ r tempReg=[] ∧ r workReg=[]

/-- The second inequality reserves enough length for all remaining
additions; consuming a multiplier bit pays for its possible addition. -/
def MultiplyBounded (B C : Nat) (r : Store) : Prop :=
  (r factorReg).length+(r bitsReg).length≤B ∧
  (r accumulatorReg).length+(r bitsReg).length*(B+1)≤C

def zeroIteration := seq (pop bitsReg) (push factorReg false)
def oneIteration := seq (pop bitsReg) (seq accumulate (push factorReg false))

def multiplyBody := peekCase bitsReg (stop 6 false) zeroIteration oneIteration

def multiplyBodyEncoding := Encoding.unit.sum (Encoding.unit.sum
  ((Encoding.bool.sum Encoding.bool).sum
    (Encoding.bool.sum (accumulateEncoding.sum Encoding.bool))))

def multiplyNext (r : Store) (b : Bool) : Store :=
  let p := set r bitsReg (r bitsReg).tail
  let q := if b then accumulated p else p
  set q factorReg (false::r factorReg)

def multiplyFinish (r : Store) : Store :=
  set (set (set r factorReg (List.replicate (r bitsReg).length false++r factorReg)) bitsReg [])
    accumulatorReg (multiplyAcc (r factorReg) (r bitsReg) (r accumulatorReg))

/-- A single multiplier-bit body has a counted linear cost in its current
operand and accumulator lengths. -/
theorem multiplyBody_cons (r : Store) (b : Bool) (bs : Word)
    (hb : r bitsReg=b::bs) (hc : MultiplyClean r) :
    ∃t, t≤14*(r factorReg).length+9*(r accumulatorReg).length+27 ∧
      Exec multiplyBody multiplyBody.start r t (true,multiplyNext r b) := by
  have hpop := exec_pop bitsReg r
  let p := set r bitsReg (r bitsReg).tail
  cases b with
  | false =>
    have hshift := exec_push factorReg false p
    have hseq := exec_seq (pop bitsReg) (push factorReg false) hpop hshift
    have he := exec_peekCase_zero bitsReg (stop 6 false) zeroIteration oneIteration hb hseq
    refine ⟨5,by omega,?_⟩
    change Exec multiplyBody (.inl ()) r 5 (true,multiplyNext r false)
    simpa [multiplyBody,multiplyNext,p] using he
  | true =>
    obtain ⟨t,ht,hacc⟩ := accumulate_runs p
      (by simpa [p] using hc.1) (by simpa [p] using hc.2.1) (by simpa [p] using hc.2.2)
    have hshift := exec_push factorReg false (accumulated p)
    have hseq := exec_seq (pop bitsReg) (seq accumulate (push factorReg false)) hpop
      (exec_seq accumulate (push factorReg false) hacc hshift)
    have he := exec_peekCase_one bitsReg (stop 6 false) zeroIteration oneIteration hb hseq
    have ht' : t≤14*(r factorReg).length+9*(r accumulatorReg).length+22 := by
      simpa [p] using ht
    refine ⟨t+5,by omega,?_⟩
    change Exec multiplyBody (.inl ()) r (t+5) (true,multiplyNext r true)
    simpa [multiplyBody,multiplyNext,p,accumulated,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using he

theorem multiplyBody_nil (r : Store) (hb : r bitsReg=[]) :
    Exec multiplyBody multiplyBody.start r 2 (false,r) :=
  exec_peekCase_empty bitsReg (stop 6 false) zeroIteration oneIteration hb (exec_stop 6 false r)

theorem multiplyNext_clean (r : Store) (b : Bool) (hc : MultiplyClean r) :
    MultiplyClean (multiplyNext r b) := by
  cases b <;> simpa [MultiplyClean,multiplyNext,accumulated] using hc

theorem multiplyNext_bounded (B C : Nat) (r : Store) (b : Bool) (bs : Word)
    (hb : r bitsReg=b::bs) (h : MultiplyBounded B C r) :
    MultiplyBounded B C (multiplyNext r b) := by
  have hA : (r factorReg).length+(bs.length+1)≤B := by
    simpa only [hb,List.length_cons] using h.1
  have hC : (r accumulatorReg).length+(bs.length+1)*(B+1)≤C := by
    simpa only [hb,List.length_cons] using h.2
  have hadd := add_length (r factorReg) (r accumulatorReg)
  cases b
  · simp only [MultiplyBounded,multiplyNext,Bool.false_eq_true,↓reduceIte]
    constructor
    · simpa [hb,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hA
    · have hh : (r accumulatorReg).length+bs.length*(B+1)≤C := by
        rw [Nat.succ_mul] at hC
        omega
      simpa [hb] using hh
  · simp only [MultiplyBounded,multiplyNext,↓reduceIte]
    constructor
    · simpa [accumulated,hb,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hA
    · have hh : (add (r factorReg) (r accumulatorReg)).length+bs.length*(B+1)≤C := by
        rw [Nat.succ_mul] at hC
        omega
      simpa [accumulated,hb] using hh

/-- The semantic completion state is invariant under one executed bit step. -/
theorem multiplyFinish_next (r : Store) (b : Bool) (bs : Word)
    (hb : r bitsReg=b::bs) : multiplyFinish (multiplyNext r b)=multiplyFinish r := by
  funext j
  by_cases hA : j=factorReg
  · subst j
    cases b <;> simp [multiplyFinish,multiplyNext,accumulated,hb,
      MachineCounting.Serializer.replicate_append_bit]
  · by_cases hB : j=bitsReg
    · subst j
      simp [multiplyFinish]
    · by_cases hC : j=accumulatorReg
      · subst j
        cases b <;> simp [multiplyFinish,multiplyNext,accumulated,hb,multiplyAcc]
      · cases b <;> simp [multiplyFinish,multiplyNext,accumulated,StackMachine.set,hA,hB,hC]

theorem multiplyFinish_nil (r : Store) (hb : r bitsReg=[]) : multiplyFinish r=r := by
  unfold multiplyFinish
  simp only [hb,List.length_nil,List.replicate_zero,List.nil_append,multiplyAcc]
  rw [set_unchanged,←hb,set_unchanged,set_unchanged]

def multiplyLoop := loop multiplyBody
def multiplyStepBudget (B C : Nat) : Nat := 14*B+9*C+27

/-- All operand words terminate after one guarded iteration per multiplier
bit, and all intermediate accumulator lengths satisfy the concrete capacity. -/
theorem multiplyLoop_runs (B C : Nat) (r : Store)
    (hc : MultiplyClean r) (hbound : MultiplyBounded B C r) :
    ∃t, t≤(r bitsReg).length*multiplyStepBudget B C+2 ∧
      Exec multiplyLoop multiplyLoop.start r t (true,multiplyFinish r) := by
  cases hb : r bitsReg with
  | nil =>
    rw [multiplyFinish_nil r hb]
    exact ⟨2,by simp,exec_loop_exit multiplyBody (multiplyBody_nil r hb)⟩
  | cons b bs =>
    have hnclean := multiplyNext_clean r b hc
    have hnbound := multiplyNext_bounded B C r b bs hb hbound
    obtain ⟨s,hs,hrest⟩ := multiplyLoop_runs B C (multiplyNext r b) hnclean hnbound
    obtain ⟨t,ht,hfirst⟩ := multiplyBody_cons r b bs hb hc
    have hA : (r factorReg).length≤B := by have := hbound.1; omega
    have hC : (r accumulatorReg).length≤C := by have := hbound.2; omega
    have hcost : t≤multiplyStepBudget B C := by unfold multiplyStepBudget; omega
    have hremaining : ((multiplyNext r b) bitsReg).length=bs.length := by
      cases b <;> simp [multiplyNext,accumulated,hb]
    rw [hremaining] at hs
    rw [multiplyFinish_next r b bs hb] at hrest
    have he := exec_loop_next multiplyBody hfirst hrest
    refine ⟨t+s,?_,he⟩
    rw [List.length_cons,Nat.succ_mul]
    omega
termination_by (r bitsReg).length
decreasing_by
  cases b <;> simp [multiplyNext,accumulated,hb]

/-- The final shifted multiplicand and accumulator stay within the same
concrete polynomial capacities used to count the loop. -/
theorem multiplyFinish_lengths (B C : Nat) (r : Store) (h : MultiplyBounded B C r) :
    ((multiplyFinish r) factorReg).length≤B ∧
    ((multiplyFinish r) accumulatorReg).length≤C := by
  constructor
  · simpa [multiplyFinish,Nat.add_comm] using h.1
  · have hl := multiplyAcc_length (r factorReg) (r bitsReg) (r accumulatorReg)
    have hm := Nat.mul_le_mul_left (r bitsReg).length (Nat.succ_le_succ h.1)
    change (r bitsReg).length*((r factorReg).length+(r bitsReg).length+1)≤
      (r bitsReg).length*(B+1) at hm
    have hh : (multiplyAcc (r factorReg) (r bitsReg) (r accumulatorReg)).length≤C := by
      have := h.2
      omega
    simpa [multiplyFinish] using hh

def multiplyProgram := seq multiplyLoop (copy accumulatorReg factorReg workReg)
def multiplyProgramEncoding := multiplyBodyEncoding.sum copyMapEncoding

def multiplyResult (r : Store) : Store :=
  set (multiplyFinish r) factorReg (multiplyAcc (r factorReg) (r bitsReg) (r accumulatorReg))

/-- Actual primitive-instruction multiplication with the exact literal
binary result placed in register zero. -/
theorem multiplyProgram_runs (B C : Nat) (r : Store)
    (hc : MultiplyClean r) (hbound : MultiplyBounded B C r) :
    ∃t, t≤(r bitsReg).length*multiplyStepBudget B C+B+5*C+8 ∧
      Exec multiplyProgram multiplyProgram.start r t (true,multiplyResult r) := by
  obtain ⟨t,ht,he⟩ := multiplyLoop_runs B C r hc hbound
  have hw : (multiplyFinish r) workReg=[] := by simpa [multiplyFinish] using hc.2.2
  have hcopy := exec_copy accumulatorReg factorReg workReg (by decide) (by decide) (by decide)
    (multiplyFinish r) hw
  have hout : set (multiplyFinish r) factorReg ((multiplyFinish r) accumulatorReg)=multiplyResult r := by
    simp [multiplyResult,multiplyFinish]
  rw [hout] at hcopy
  obtain ⟨hA,hC⟩ := multiplyFinish_lengths B C r hbound
  exact ⟨t+(((multiplyFinish r) factorReg).length+5*((multiplyFinish r) accumulatorReg).length+6),
    by omega,exec_seq multiplyLoop (copy accumulatorReg factorReg workReg) he hcopy⟩

end ConvexUnfolding.TargetRuntime.BinaryArithmetic
