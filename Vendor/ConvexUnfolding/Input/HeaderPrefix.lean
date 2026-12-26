module

public import ConvexUnfolding.Machines.Verifier.Registers
import Lean.Elab.Tactic.Omega

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

A statically assembled, explicitly finite stack program matching a literal
word pfx. Every tested bit is an individual pop instruction.
-/

@[expose] public section
namespace ConvexUnfolding.CNSVerifier.Full

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (set branch)

def stripPrefix : Word → Word → Option Word
  | [],bits => some bits
  | _::_,[] => none
  | p::ps,b::bs => if b=p then stripPrefix ps bs else none

theorem stripPrefix_correct (pfx bits tail : Word) :
    stripPrefix pfx bits=some tail ↔ bits=pfx++tail := by
  induction pfx generalizing bits with
  | nil => simp [stripPrefix]
  | cons p ps ih =>
    cases bits with
    | nil => simp [stripPrefix]
    | cons b bs =>
      by_cases h : b=p
      · subst b; simpa [stripPrefix] using ih bs
      · simp [stripPrefix,h]

def matchBit (expected : Bool) : Program 12 (Fin 3) where
  start := 0
  code q := if q=0 then .pop source 1 (if expected then 1 else 2) (if expected then 2 else 1)
    else if q=1 then .halt false else .halt true

theorem matchBit_empty (expected : Bool) (r : Store) (hr : r source=[]) :
    Exec (matchBit expected) 0 r 2 (false,set r source []) := by
  apply Exec.next (q' := 1) (r' := set r source [])
  · simp [StackProgram.step,matchBit,hr,branch]
  · exact .halt (by simp [StackProgram.step,matchBit])

theorem matchBit_cons (expected seen : Bool) (tail : Word) (r : Store)
    (hr : r source=seen::tail) :
    Exec (matchBit expected) 0 r 2 (seen==expected,set r source tail) := by
  apply Exec.next (q' := if seen==expected then 2 else 1) (r' := set r source tail)
  · cases expected <;> cases seen <;> simp [StackProgram.step,matchBit,hr,branch]
  · exact .halt (by cases expected <;> cases seen <;> simp [StackProgram.step,matchBit])

def PrefixLabel : Word → Type
  | [] => Unit
  | _::ps => Sum (Fin 3) (PrefixLabel ps)

def matchPrefix : (pfx : Word) → Program 12 (PrefixLabel pfx)
  | [] => {start := (), code := fun _ => .halt true}
  | p::ps => seq (matchBit p) (matchPrefix ps)

def prefixEncoding : (pfx : Word) → Encoding (PrefixLabel pfx)
  | [] => Encoding.unit
  | _::ps => (Encoding.fin 2).sum (prefixEncoding ps)

def PrefixResult (pfx : Word) (r : Store) (decision : Bool) (out : Store) : Prop :=
  match stripPrefix pfx (r source) with
  | none => decision=false
  | some tail => decision=true ∧ out=set r source tail

theorem matchPrefix_runs (pfx : Word) (r : Store) :
    ∃ time decision out, time≤2*pfx.length+1 ∧
      Exec (matchPrefix pfx) (matchPrefix pfx).start r time (decision,out) ∧
      PrefixResult pfx r decision out := by
  induction pfx generalizing r with
  | nil =>
    exact ⟨1,true,r,by simp,.halt rfl,⟨rfl,(set_unchanged r source).symm⟩⟩
  | cons p ps ih =>
    cases hr : r source with
    | nil =>
      have he := exec_seq_failure (matchBit p) (matchPrefix ps) (matchBit_empty p r hr)
      exact ⟨2,false,set r source [],by simp; omega,he,by simp [PrefixResult,stripPrefix,hr]⟩
    | cons b bs =>
      by_cases hb : b=p
      · subst b
        have hbit : Exec (matchBit p) 0 r 2 (true,set r source bs) := by
          simpa using matchBit_cons p p bs r hr
        obtain ⟨time,decision,out,ht,he,hs⟩ := ih (set r source bs)
        have hall := exec_seq (matchBit p) (matchPrefix ps) hbit he
        refine ⟨2+time,decision,out,by simp only [List.length_cons]; omega,hall,?_⟩
        unfold PrefixResult at hs ⊢
        simp only [StackMachine.set_same] at hs
        simp only [hr,stripPrefix,ite_true]
        cases hp : stripPrefix ps bs with
        | none => simpa only [hp] using hs
        | some tail => simpa only [hp,set_overwrite] using hs
      · have hbfalse : (b==p)=false := by cases b <;> cases p <;> simp_all
        have hbit : Exec (matchBit p) 0 r 2 (false,set r source bs) := by
          simpa only [hbfalse] using matchBit_cons p b bs r hr
        have he := exec_seq_failure (matchBit p) (matchPrefix ps) hbit
        exact ⟨2,false,set r source bs,by simp; omega,he,by simp [PrefixResult,stripPrefix,hr,hb]⟩

end ConvexUnfolding.CNSVerifier.Full
