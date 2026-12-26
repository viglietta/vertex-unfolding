module

public import ConvexUnfolding.Machines.Arithmetic.BinaryDivideStep

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

The actual long-division bit loop. Each iteration consumes one dividend bit,
pushes it into the remainder and invokes exactly one counted reduce phase.
The length reserve gives a quadratic instruction bound without assumptions
about the represented dividend or divisor magnitude.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryArithmetic.Division

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (set)

def ScanBounded (B : Nat) (r : Store) : Prop :=
  (r remainderReg).length+(r scanReg).length≤B ∧
  (r divisorReg).length+(r scanReg).length≤B ∧
  (r quotientReg).length+(r scanReg).length≤B

def bitStep (b : Bool) := seq (pop scanReg) (seq (push remainderReg b) reduceProgram)
def bitStepEncoding := Encoding.bool.sum (Encoding.bool.sum reduceProgramEncoding)
def divideBody := peekCase scanReg (stop 6 false) (bitStep false) (bitStep true)
def divideBodyEncoding := Encoding.unit.sum (Encoding.unit.sum (bitStepEncoding.sum bitStepEncoding))

def divideNext (r : Store) (b : Bool) : Store :=
  reduced (set (set r scanReg (r scanReg).tail) remainderReg (b::r remainderReg))

def scanFinish (r : Store) : Store :=
  let result := divideScan (r divisorReg) (r scanReg) (r quotientReg) (r remainderReg)
  set (set (set r scanReg []) quotientReg result.1) remainderReg result.2

theorem divideBody_cons (r : Store) (b : Bool) (bs : Word)
    (hb : r scanReg=b::bs) (hc : Clean r) :
    ∃t, t≤11*((r remainderReg).length+1)+10*(r divisorReg).length+26 ∧
      Exec divideBody divideBody.start r t (true,divideNext r b) := by
  let p := set r scanReg (r scanReg).tail
  let q := set p remainderReg (b::r remainderReg)
  have hpop := exec_pop scanReg r
  have hpush := exec_push remainderReg b p
  have hpush' : Exec (push remainderReg b) false p 2 (true,q) := by simpa [p,q] using hpush
  have hclean : Clean q := by simpa [Clean,p,q] using hc
  obtain ⟨t,ht,he⟩ := reduceProgram_runs q hclean
  have hbit := exec_seq (pop scanReg) _ hpop (exec_seq (push remainderReg b) reduceProgram hpush' he)
  have ht' : t≤11*((r remainderReg).length+1)+10*(r divisorReg).length+21 := by
    simpa [q,p] using ht
  refine ⟨t+5,by omega,?_⟩
  change Exec divideBody (.inl ()) r (t+5) (true,divideNext r b)
  cases b
  · have hh := exec_peekCase_zero scanReg (stop 6 false) (bitStep false) (bitStep true) hb hbit
    simpa [divideBody,divideNext,p,q,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh
  · have hh := exec_peekCase_one scanReg (stop 6 false) (bitStep false) (bitStep true) hb hbit
    simpa [divideBody,divideNext,p,q,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

theorem divideBody_nil (r : Store) (hb : r scanReg=[]) :
    Exec divideBody divideBody.start r 2 (false,r) :=
  exec_peekCase_empty scanReg (stop 6 false) (bitStep false) (bitStep true) hb (exec_stop 6 false r)

theorem divideNext_clean (r : Store) (b : Bool) (hc : Clean r) : Clean (divideNext r b) := by
  apply reduced_clean
  simpa [Clean] using hc

theorem divideNext_bounded (B : Nat) (r : Store) (b : Bool) (bs : Word)
    (hb : r scanReg=b::bs) (h : ScanBounded B r) : ScanBounded B (divideNext r b) := by
  have hl := divisionStep_lengths (r divisorReg) b (r quotientReg) (r remainderReg)
  have hR : ((divideNext r b) remainderReg).length≤max ((r remainderReg).length+1) (r divisorReg).length := by
    simpa [divideNext,reduced,divisionStep] using hl.2
  have hQ : ((divideNext r b) quotientReg).length=(r quotientReg).length+1 := by
    simp [divideNext,reduced]
  have hB : (divideNext r b) scanReg=bs := by simp [divideNext,reduced,hb]
  have hD : (divideNext r b) divisorReg=r divisorReg := by simp [divideNext,reduced]
  unfold ScanBounded
  rw [hB,hD,hQ]
  have h1 := h.1
  have h2 := h.2.1
  have h3 := h.2.2
  simp only [hb,List.length_cons] at h1 h2 h3
  exact ⟨by omega,by omega,by omega⟩

theorem scanFinish_next (r : Store) (b : Bool) (bs : Word) (hb : r scanReg=b::bs) :
    scanFinish (divideNext r b)=scanFinish r := by
  funext j
  by_cases hR : j=remainderReg
  · subst j; simp [scanFinish,divideNext,reduced,hb,divideScan,divisionStep]
  · by_cases hQ : j=quotientReg
    · subst j; simp [scanFinish,divideNext,reduced,hb,divideScan,divisionStep]
    · by_cases hB : j=scanReg
      · subst j; simp [scanFinish]
      · simp [scanFinish,divideNext,reduced,StackMachine.set,hR,hQ,hB]

theorem scanFinish_nil (r : Store) (hb : r scanReg=[]) : scanFinish r=r := by
  unfold scanFinish
  simp only [hb,divideScan]
  have hh := set_unchanged r scanReg
  rw [hb] at hh
  rw [hh,set_unchanged,set_unchanged]

def divisionLoop := loop divideBody
def divisionStepBudget (B : Nat) : Nat := 21*B+26

/-- Exact long-division loop result and a counted quadratic-in-input-size
bound, proved by recursion on the remaining dividend bits. -/
theorem divisionLoop_runs (B : Nat) (r : Store) (hc : Clean r) (hbound : ScanBounded B r) :
    ∃t, t≤(r scanReg).length*divisionStepBudget B+2 ∧
      Exec divisionLoop divisionLoop.start r t (true,scanFinish r) := by
  cases hb : r scanReg with
  | nil =>
    rw [scanFinish_nil r hb]
    exact ⟨2,by simp,exec_loop_exit divideBody (divideBody_nil r hb)⟩
  | cons b bs =>
    obtain ⟨s,hs,hrest⟩ := divisionLoop_runs B (divideNext r b)
      (divideNext_clean r b hc) (divideNext_bounded B r b bs hb hbound)
    obtain ⟨t,ht,hfirst⟩ := divideBody_cons r b bs hb hc
    have hR : (r remainderReg).length+1≤B := by
      have hh := hbound.1
      simp only [hb,List.length_cons] at hh
      omega
    have hD : (r divisorReg).length≤B := by have := hbound.2.1; omega
    have hcost : t≤divisionStepBudget B := by unfold divisionStepBudget; omega
    have hremaining : ((divideNext r b) scanReg).length=bs.length := by simp [divideNext,reduced,hb]
    rw [hremaining] at hs
    rw [scanFinish_next r b bs hb] at hrest
    refine ⟨t+s,?_,exec_loop_next divideBody hfirst hrest⟩
    rw [List.length_cons,Nat.succ_mul]
    omega
termination_by (r scanReg).length
decreasing_by simp [divideNext,reduced,hb]

theorem scanFinish_clean (r : Store) (hc : Clean r) : Clean (scanFinish r) := by
  simpa [Clean,scanFinish] using hc

theorem scanFinish_lengths (B : Nat) (r : Store) (h : ScanBounded B r) :
    ((scanFinish r) quotientReg).length≤B ∧ ((scanFinish r) remainderReg).length≤B := by
  have hh := divideScan_lengths (r divisorReg) (r scanReg) (r quotientReg) (r remainderReg) B h.2.2 h.1 h.2.1
  simpa [scanFinish] using hh

end ConvexUnfolding.TargetRuntime.BinaryArithmetic.Division
