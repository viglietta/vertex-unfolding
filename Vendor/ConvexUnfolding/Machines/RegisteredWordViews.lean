module

public import ConvexUnfolding.Machines.RegisteredBooleanWords

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Actual registered head-bit and tail views for completed parser output.
The input-length cost of pairing and cleanup remains in the proof; head
inspection is not used to pretend that an entire transducer runs for free.
-/

@[expose] public section
namespace ConvexUnfolding.SectionE.RegisteredWordViews

open Complexity Complexity.StackProgram
open Complexity.StackMachine (set)

def tailWord (w : Word) := w.tail
def tailProgram : Program 6 (Fin 2) where
  start := 0
  code := fun q => if q=0 then .pop 0 1 1 1 else .halt true

theorem tailProgram_runs (w : Word) :
    ∃t out, t≤2 ∧ Exec tailProgram tailProgram.start (StackPair.initial w) t (true,out) ∧
      out 0=tailWord w := by
  let r := StackPair.initial w
  let out := set r (0:Fin 7) w.tail
  have hp : StackProgram.step tailProgram 0 r=.inr (1,out) := by
    cases w with
    | nil => simp [StackProgram.step,tailProgram,r,out,StackPair.initial,StackPair.input,StackMachine.branch]
    | cons b bs => cases b <;>
        simp [StackProgram.step,tailProgram,r,out,StackPair.initial,StackPair.input,StackMachine.branch]
  have hh : StackProgram.step tailProgram 1 out=.inl (true,out) := by
    simp [StackProgram.step,tailProgram]
  exact ⟨2,out,Nat.le_refl _,Exec.next hp (Exec.halt hh),by simp [out,tailWord]⟩

def tailStack : StackMachine.Machine := StackProgram.compile tailProgram (Encoding.fin 1)

theorem tailWord_polyTime : PolyTime tailWord := by
  apply StackCompile.polyTime_of_stack tailStack (fun _ => 2) (PolynomialBound.constant 2)
  intro w
  obtain ⟨t,out,ht,he,ho⟩ := tailProgram_runs w
  exact ⟨t,out,ht,compile_exec (Encoding.fin 1) he,ho⟩

def headWord := RegisteredBooleanWords.combine (fun a _ => a) (fun w => w)
  RegisteredBooleanWords.emptyWord
def oneWord := RegisteredBooleanWords.combine (fun _ _ => true)
  RegisteredBooleanWords.emptyWord RegisteredBooleanWords.emptyWord

theorem headWord_spec (w : Word) : headWord w=[w.headD false] := by
  simp [headWord,RegisteredBooleanWords.combine_spec]

theorem oneWord_spec (w : Word) : oneWord w=[true] := by
  simp [oneWord,RegisteredBooleanWords.combine_spec]

theorem headWord_polyTime : PolyTime headWord :=
  RegisteredBooleanWords.combine_polyTime _ _ _ polyTime_id RegisteredBooleanWords.emptyWord_polyTime

theorem oneWord_polyTime : PolyTime oneWord :=
  RegisteredBooleanWords.combine_polyTime _ _ _ RegisteredBooleanWords.emptyWord_polyTime
    RegisteredBooleanWords.emptyWord_polyTime

end ConvexUnfolding.SectionE.RegisteredWordViews
