module

public import ConvexUnfolding.Machines.Arithmetic.BinarySubtractWords
public import ConvexUnfolding.Machines.Arithmetic.BinaryAdd
public import Complexity.StackThreeSAT

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Actual finite borrow control for binary comparison and subtraction. The
loop visits operand bits, with two pops and one difference-bit push per
position. Its final decision is exactly absence of unsigned underflow.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryArithmetic

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (set branch)

def subLoop : Program 6 AddLabel where
  start := .loop false
  code
    | .loop c => .pop leftReg (.leftEmpty c) (.leftBit c false) (.leftBit c true)
    | .leftEmpty c => .pop rightReg (.finish c) (.emit c false false) (.emit c false true)
    | .leftBit c a => .pop rightReg (.emit c a false) (.emit c a false) (.emit c a true)
    | .emit c a b => .push outputReg (differenceBit c a b) (.loop (borrowBit c a b))
    | .finish false => .halt true
    | .finish true => .halt false
    | .done => .halt false

def subNext (r : Store) (c : Bool) (a b : Word) : Store :=
  set (set (set r leftReg a.tail) rightReg b.tail) outputReg
    (differenceBit c (a.headD false) (b.headD false)::r outputReg)

def subFinish (r : Store) (c : Bool) (a b : Word) : Store :=
  set (set (set r leftReg []) rightReg []) outputReg
    ((subCarry c a b).2.reverse++r outputReg)

theorem subLoop_continue (c : Bool) (a b : Word) (r : Store)
    (ha : r leftReg=a) (hb : r rightReg=b) (hn : a≠[] ∨ b≠[])
    {t : Nat} {result : Bool × Store}
    (he : Exec subLoop (.loop (borrowBit c (a.headD false) (b.headD false)))
      (subNext r c a b) t result) :
    Exec subLoop (.loop c) r (t+3) result := by
  have h1 : StackProgram.step subLoop (.loop c) r =
      .inr (afterLeft c a,set r leftReg a.tail) := by
    cases a with
    | nil => simp [StackProgram.step,subLoop,ha,branch,afterLeft]
    | cons x xs => cases x <;> simp [StackProgram.step,subLoop,ha,branch,afterLeft]
  have h2 : StackProgram.step subLoop (afterLeft c a) (set r leftReg a.tail) =
      .inr (.emit c (a.headD false) (b.headD false),
        set (set r leftReg a.tail) rightReg b.tail) := by
    cases a with
    | nil =>
      cases b with
      | nil => simp at hn
      | cons y ys => cases y <;> simp [StackProgram.step,subLoop,hb,branch,afterLeft]
    | cons x xs =>
      cases b with
      | nil => simp [StackProgram.step,subLoop,hb,branch,afterLeft]
      | cons y ys => cases y <;> simp [StackProgram.step,subLoop,hb,branch,afterLeft]
  have h3 : StackProgram.step subLoop (.emit c (a.headD false) (b.headD false))
      (set (set r leftReg a.tail) rightReg b.tail) =
      .inr (.loop (borrowBit c (a.headD false) (b.headD false)),subNext r c a b) := by
    simp [StackProgram.step,subLoop,subNext]
  exact Exec.next h1 (Exec.next h2 (Exec.next h3 he))

theorem subFinish_next (c : Bool) (a b : Word) (r : Store) (hn : a≠[] ∨ b≠[]) :
    subFinish (subNext r c a b) (borrowBit c (a.headD false) (b.headD false)) a.tail b.tail =
      subFinish r c a b := by
  rw [subFinish,subFinish,subCarry_step c a b hn]
  funext j
  by_cases ho : j=outputReg
  · subst j; simp [subNext,List.reverse_cons,List.append_assoc]
  · by_cases hl : j=leftReg
    · subst j; simp [ho,subNext]
    · by_cases hr : j=rightReg
      · subst j; simp [ho,subNext]
      · simp [subNext,StackMachine.set,ho,hl,hr]

/-- Exact borrow decision, exact output bits, and a linear counted loop
on every operand pair, including underflow and padded representations. -/
theorem subLoop_runs (c : Bool) (a b : Word) (r : Store)
    (ha : r leftReg=a) (hb : r rightReg=b) :
    ∃t, t≤3*(a.length+b.length)+3 ∧
      Exec subLoop (.loop c) r t (!(subCarry c a b).1,subFinish r c a b) := by
  by_cases hz : a=[] ∧ b=[]
  · rcases hz with ⟨rfl,rfl⟩
    have hla : set r leftReg []=r := by rw [←ha]; exact set_unchanged _ _
    have hra : set r rightReg []=r := by rw [←hb]; exact set_unchanged _ _
    have h1 : StackProgram.step subLoop (.loop c) r=.inr (.leftEmpty c,r) := by
      simp [StackProgram.step,subLoop,ha,branch,hla]
    have h2 : StackProgram.step subLoop (.leftEmpty c) r=.inr (.finish c,r) := by
      simp [StackProgram.step,subLoop,hb,branch,hra]
    have hf : subFinish r c [] []=r := by simp [subFinish,subCarry,hla,hra,set_unchanged]
    rw [hf]
    cases c <;> exact ⟨3,by simp,Exec.next h1 (Exec.next h2
      (.halt (by simp [StackProgram.step,subLoop,subCarry])))⟩
  · have hn : a≠[] ∨ b≠[] := by
      by_cases ha : a=[]
      · exact Or.inr (fun hb => hz ⟨ha,hb⟩)
      · exact Or.inl ha
    obtain ⟨t,ht,he⟩ := subLoop_runs (borrowBit c (a.headD false) (b.headD false))
      a.tail b.tail (subNext r c a b) (by simp [subNext]) (by simp [subNext])
    rw [subFinish_next c a b r hn] at he
    have hborrow : (subCarry (borrowBit c (a.headD false) (b.headD false)) a.tail b.tail).1=
        (subCarry c a b).1 := by rw [subCarry_step c a b hn]
    rw [hborrow] at he
    have hdec := tails_decrease a b hn
    exact ⟨t+3,by omega,subLoop_continue c a b r ha hb hn he⟩
termination_by a.length+b.length
decreasing_by exact tails_decrease a b hn

def binaryResult (r : Store) (word : Word) : Store :=
  set (set (set r leftReg word) rightReg []) outputReg []

theorem subFinish_cleanup (r : Store) (c : Bool) (a b word : Word) :
    set (set (subFinish r c a b) outputReg []) leftReg word=binaryResult r word := by
  funext j
  by_cases h0 : j=leftReg
  · subst j; simp [binaryResult]
  · by_cases h1 : j=rightReg
    · subst j; simp [subFinish,binaryResult]
    · by_cases h2 : j=outputReg
      · subst j; simp [binaryResult]
      · simp [subFinish,binaryResult,StackMachine.set,h0,h1,h2]

def subtractProgram := StackThreeSAT.branchResult subLoop (transfer outputReg leftReg) (clear outputReg)
def subtractProgramEncoding := addLoopEncoding.sum ((Encoding.fin 3).sum Encoding.bool)

/-- Underflow returns the empty zero word, while ordinary subtraction
returns all emitted difference bits. Both operand and temporary registers
are consumed, so this primitive can be reused in later arithmetic phases. -/
theorem subtractProgram_runs (a b : Word) (r : Store)
    (ha : r leftReg=a) (hb : r rightReg=b) (ho : r outputReg=[]) :
    ∃t, t≤5*(a.length+b.length)+5 ∧
      Exec subtractProgram subtractProgram.start r t (true,binaryResult r (subtract a b)) := by
  obtain ⟨t,ht,he⟩ := subLoop_runs false a b r ha hb
  change Exec subLoop subLoop.start r t (!less a b,subFinish r false a b) at he
  have hlen : ((subFinish r false a b) outputReg).length=max a.length b.length := by
    simp [subFinish,ho,subCarry_length]
  cases hl : less a b with
  | false =>
    have hh : Exec subLoop subLoop.start r t (true,subFinish r false a b) := by
      simpa only [hl,Bool.not_false] using he
    have hx := exec_transfer outputReg leftReg (by decide) (subFinish r false a b)
    have hf : ((subFinish r false a b) outputReg).reverse++(subFinish r false a b) leftReg=
        subtract a b := by simp [subFinish,ho,subtract,hl,difference]
    rw [hf,subFinish_cleanup,hlen] at hx
    exact ⟨t+(2*max a.length b.length+2),by omega,
      StackThreeSAT.exec_branchResult_true subLoop _ _ hh hx⟩
  | true =>
    have hh : Exec subLoop subLoop.start r t (false,subFinish r false a b) := by
      simpa only [hl,Bool.not_true] using he
    have hx := exec_clear outputReg (subFinish r false a b)
    have hout : set (subFinish r false a b) outputReg []=binaryResult r (subtract a b) := by
      have heq := subFinish_cleanup r false a b []
      have hz : (set (subFinish r false a b) outputReg []) leftReg=[] := by simp [subFinish]
      have hh := set_unchanged (set (subFinish r false a b) outputReg []) leftReg
      rw [hz] at hh
      rw [hh] at heq
      simpa [subtract,hl] using heq
    rw [hout,hlen] at hx
    exact ⟨t+(max a.length b.length+2),by omega,
      StackThreeSAT.exec_branchResult_false subLoop _ _ hh hx⟩

def writeComparison (b : Bool) := seq (clear outputReg) (push leftReg b)
def compareProgram := StackThreeSAT.branchResult subLoop (writeComparison false) (writeComparison true)
def compareProgramEncoding := addLoopEncoding.sum
  ((Encoding.bool.sum Encoding.bool).sum (Encoding.bool.sum Encoding.bool))

theorem writeComparison_runs (r : Store) (b : Bool) (h : r leftReg=[]) :
    Exec (writeComparison b) (writeComparison b).start r ((r outputReg).length+4)
      (true,set (set r outputReg []) leftReg [b]) := by
  have hc := exec_clear outputReg r
  have hp := exec_push leftReg b (set r outputReg [])
  have he := exec_seq (clear outputReg) (push leftReg b) hc hp
  change Exec (writeComparison b) (.inl false) r ((r outputReg).length+4) _
  simpa [writeComparison,h,Nat.add_assoc] using he

/-- The actual machine writes one bit for unsigned strict comparison. -/
theorem compareProgram_runs (a b : Word) (r : Store)
    (ha : r leftReg=a) (hb : r rightReg=b) (ho : r outputReg=[]) :
    ∃t, t≤4*(a.length+b.length)+7 ∧
      Exec compareProgram compareProgram.start r t (true,binaryResult r [less a b]) := by
  obtain ⟨t,ht,he⟩ := subLoop_runs false a b r ha hb
  change Exec subLoop subLoop.start r t (!less a b,subFinish r false a b) at he
  have hlen : ((subFinish r false a b) outputReg).length=max a.length b.length := by
    simp [subFinish,ho,subCarry_length]
  have hw := writeComparison_runs (subFinish r false a b) (less a b) (by simp [subFinish])
  rw [subFinish_cleanup,hlen] at hw
  refine ⟨t+(max a.length b.length+4),by omega,?_⟩
  cases hl : less a b
  · have hh : Exec subLoop subLoop.start r t (true,subFinish r false a b) := by
      simpa only [hl,Bool.not_false] using he
    rw [hl] at hw
    exact StackThreeSAT.exec_branchResult_true subLoop _ _ hh hw
  · have hh : Exec subLoop subLoop.start r t (false,subFinish r false a b) := by
      simpa only [hl,Bool.not_true] using he
    rw [hl] at hw
    exact StackThreeSAT.exec_branchResult_false subLoop _ _ hh hw

end ConvexUnfolding.TargetRuntime.BinaryArithmetic
