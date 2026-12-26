module

public import ConvexUnfolding.Machines.Arithmetic.BinaryWords

/-!
# Counted finite-control binary addition

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Every loop iteration uses two individual stack pops and one one-bit push.
The two operand values are never expanded into unary counters. The finite
carry logic is encoded explicitly into nineteen machine control states.
-/

@[expose] public section

namespace ConvexUnfolding.TargetRuntime.BinaryArithmetic

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (Registers set branch)

abbrev Store := Registers 6
abbrev leftReg : Fin 7 := 0
abbrev rightReg : Fin 7 := 1
abbrev outputReg : Fin 7 := 2
attribute [simp] leftReg rightReg outputReg

inductive AddLabel where
  | loop : Bool → AddLabel
  | leftEmpty : Bool → AddLabel
  | leftBit : Bool → Bool → AddLabel
  | emit : Bool → Bool → Bool → AddLabel
  | finish : Bool → AddLabel
  | done
deriving DecidableEq, Repr

def addLabelCode : AddLabel → Fin 19
  | .loop false => 0 | .loop true => 1
  | .leftEmpty false => 2 | .leftEmpty true => 3
  | .leftBit false false => 4 | .leftBit false true => 5
  | .leftBit true false => 6 | .leftBit true true => 7
  | .emit false false false => 8 | .emit false false true => 9
  | .emit false true false => 10 | .emit false true true => 11
  | .emit true false false => 12 | .emit true false true => 13
  | .emit true true false => 14 | .emit true true true => 15
  | .finish false => 16 | .finish true => 17 | .done => 18

def addLabelDecode (q : Fin 19) : AddLabel :=
  if q=0 then .loop false else if q=1 then .loop true
  else if q=2 then .leftEmpty false else if q=3 then .leftEmpty true
  else if q=4 then .leftBit false false else if q=5 then .leftBit false true
  else if q=6 then .leftBit true false else if q=7 then .leftBit true true
  else if q=8 then .emit false false false else if q=9 then .emit false false true
  else if q=10 then .emit false true false else if q=11 then .emit false true true
  else if q=12 then .emit true false false else if q=13 then .emit true false true
  else if q=14 then .emit true true false else if q=15 then .emit true true true
  else if q=16 then .finish false else if q=17 then .finish true else .done

def addLoopEncoding : Encoding AddLabel where
  states := 18
  encode := addLabelCode
  decode := addLabelDecode
  decode_encode q := by
    cases q with
    | loop c => cases c <;> rfl
    | leftEmpty c => cases c <;> rfl
    | leftBit c a => cases c <;> cases a <;> rfl
    | emit c a b => cases c <;> cases a <;> cases b <;> rfl
    | finish c => cases c <;> rfl
    | done => rfl

/-- An actual finite instruction graph with only Boolean pushes and pops. -/
def addLoop : Program 6 AddLabel where
  start := .loop false
  code
    | .loop c => .pop leftReg (.leftEmpty c) (.leftBit c false) (.leftBit c true)
    | .leftEmpty c => .pop rightReg (.finish c) (.emit c false false) (.emit c false true)
    | .leftBit c a => .pop rightReg (.emit c a false) (.emit c a false) (.emit c a true)
    | .emit c a b => .push outputReg (sumBit c a b) (.loop (carryBit c a b))
    | .finish false => .halt true
    | .finish true => .push outputReg true .done
    | .done => .halt true

def nextStore (r : Store) (c : Bool) (a b : Word) : Store :=
  set (set (set r leftReg a.tail) rightReg b.tail) outputReg
    (sumBit c (a.headD false) (b.headD false)::r outputReg)

def addFinish (r : Store) (c : Bool) (a b : Word) : Store :=
  set (set (set r leftReg []) rightReg []) outputReg
    ((addCarry c a b).reverse++r outputReg)

def afterLeft (c : Bool) : Word → AddLabel
  | [] => .leftEmpty c
  | a::_ => .leftBit c a

/-- One nonterminal arithmetic iteration takes exactly three primitive
instructions, irrespective of the operand values and carry. -/
theorem loop_continue (c : Bool) (a b : Word) (r : Store)
    (ha : r leftReg=a) (hb : r rightReg=b) (hn : a≠[] ∨ b≠[])
    {t : Nat} {result : Bool × Store}
    (he : Exec addLoop (.loop (carryBit c (a.headD false) (b.headD false)))
      (nextStore r c a b) t result) :
    Exec addLoop (.loop c) r (t+3) result := by
  have h1 : StackProgram.step addLoop (.loop c) r =
      .inr (afterLeft c a,set r leftReg a.tail) := by
    cases a with
    | nil => simp [StackProgram.step,addLoop,ha,branch,afterLeft]
    | cons x xs => cases x <;> simp [StackProgram.step,addLoop,ha,branch,afterLeft]
  have h2 : StackProgram.step addLoop (afterLeft c a) (set r leftReg a.tail) =
      .inr (.emit c (a.headD false) (b.headD false),
        set (set r leftReg a.tail) rightReg b.tail) := by
    cases a with
    | nil =>
      cases b with
      | nil => simp at hn
      | cons y ys => cases y <;> simp [StackProgram.step,addLoop,hb,branch,afterLeft]
    | cons x xs =>
      cases b with
      | nil => simp [StackProgram.step,addLoop,hb,branch,afterLeft]
      | cons y ys => cases y <;> simp [StackProgram.step,addLoop,hb,branch,afterLeft]
  have h3 : StackProgram.step addLoop (.emit c (a.headD false) (b.headD false))
      (set (set r leftReg a.tail) rightReg b.tail) =
      .inr (.loop (carryBit c (a.headD false) (b.headD false)),nextStore r c a b) := by
    simp [StackProgram.step,addLoop,nextStore]
  exact Exec.next h1 (Exec.next h2 (Exec.next h3 he))

/-- The emitted low bit is appended in the correct place of the reversed
output accumulator, while both input registers are consumed. -/
theorem addFinish_next (c : Bool) (a b : Word) (r : Store) (hn : a≠[] ∨ b≠[]) :
    addFinish (nextStore r c a b) (carryBit c (a.headD false) (b.headD false)) a.tail b.tail =
      addFinish r c a b := by
  rw [addFinish,addFinish,addCarry_step c a b hn]
  funext j
  by_cases ho : j=outputReg
  · subst j
    simp [nextStore,List.reverse_cons,List.append_assoc]
  · by_cases hl : j=leftReg
    · subst j
      simp [ho,nextStore]
    · by_cases hr : j=rightReg
      · subst j
        simp [ho,hl,nextStore]
      · simp [nextStore,StackMachine.set,ho,hl,hr]

/-- The full addition loop halts on all finite operand words, with an
actual instruction bound linear in their encoded lengths. -/
theorem addLoop_runs (c : Bool) (a b : Word) (r : Store)
    (ha : r leftReg=a) (hb : r rightReg=b) :
    ∃t, t≤3*(a.length+b.length)+4 ∧
      Exec addLoop (.loop c) r t (true,addFinish r c a b) := by
  by_cases hz : a=[] ∧ b=[]
  · rcases hz with ⟨rfl,rfl⟩
    have hla : set r leftReg []=r := by rw [←ha]; exact set_unchanged _ _
    have hra : set r rightReg []=r := by rw [←hb]; exact set_unchanged _ _
    have h1 : StackProgram.step addLoop (.loop c) r=.inr (.leftEmpty c,r) := by
      simp [StackProgram.step,addLoop,ha,branch,hla]
    have h2 : StackProgram.step addLoop (.leftEmpty c) r=.inr (.finish c,r) := by
      simp [StackProgram.step,addLoop,hb,branch,hra]
    cases c with
    | false =>
      have hf : addFinish r false [] []=r := by
        simp [addFinish,addCarry,hla,hra,set_unchanged]
      rw [hf]
      exact ⟨3,by simp,Exec.next h1 (Exec.next h2 (.halt rfl))⟩
    | true =>
      have hf : addFinish r true [] []=set r outputReg (true::r outputReg) := by
        simp [addFinish,addCarry,hla,hra]
      rw [hf]
      exact ⟨4,by simp,Exec.next h1 (Exec.next h2
        (Exec.next rfl (.halt rfl)))⟩
  · have hn : a≠[] ∨ b≠[] := by
      by_cases ha : a=[]
      · exact Or.inr (fun hb => hz ⟨ha,hb⟩)
      · exact Or.inl ha
    let nr := nextStore r c a b
    obtain ⟨t,ht,he⟩ := addLoop_runs (carryBit c (a.headD false) (b.headD false))
      a.tail b.tail nr (by simp [nr,nextStore]) (by simp [nr,nextStore])
    have hout := addFinish_next c a b r hn
    change addFinish nr _ _ _=addFinish r c a b at hout
    rw [hout] at he
    have hdec := tails_decrease a b hn
    exact ⟨t+3,by omega,loop_continue c a b r ha hb hn he⟩
termination_by a.length+b.length
decreasing_by exact tails_decrease a b hn

/-- Restore the little-endian result into the ordinary output register
zero using the already proved one-bit transfer primitive. -/
def addProgram : Program 6 (Sum AddLabel (Fin 4)) := seq addLoop (transfer outputReg leftReg)

def addProgramEncoding : Encoding (Sum AddLabel (Fin 4)) := addLoopEncoding.sum (Encoding.fin 3)

def addResult (r : Store) (a b : Word) : Store :=
  set (set (set r leftReg (add a b)) rightReg []) outputReg []

/-- Exact reusable stack-level semantics and a linear instruction count.
Other registers are preserved; no runtime or correctness field is assumed. -/
theorem addProgram_runs (a b : Word) (r : Store)
    (ha : r leftReg=a) (hb : r rightReg=b) (ho : r outputReg=[]) :
    ∃t, t≤5*(a.length+b.length)+8 ∧
      Exec addProgram addProgram.start r t (true,addResult r a b) := by
  obtain ⟨t,ht,he⟩ := addLoop_runs false a b r ha hb
  have hx := exec_transfer outputReg leftReg (by decide) (addFinish r false a b)
  have hl : ((addFinish r false a b) outputReg).length=(add a b).length := by
    simp [addFinish,ho,add]
  have hout : set (set (addFinish r false a b) outputReg []) leftReg
      (((addFinish r false a b) outputReg).reverse++(addFinish r false a b) leftReg)=
      addResult r a b := by
    funext j
    by_cases h0 : j=leftReg
    · subst j; simp [addFinish,addResult,ho,add]
    · by_cases h1 : j=rightReg
      · subst j; simp [addFinish,addResult,h0]
      · by_cases h2 : j=outputReg
        · subst j; simp [addFinish,addResult,h0,h1]
        · simp [addFinish,addResult,StackMachine.set,h0,h1,h2]
  rw [hl,hout] at hx
  have hall := exec_seq addLoop (transfer outputReg leftReg) he hx
  have hbnd := add_length a b
  exact ⟨t+(2*(add a b).length+2),by omega,hall⟩

end ConvexUnfolding.TargetRuntime.BinaryArithmetic
