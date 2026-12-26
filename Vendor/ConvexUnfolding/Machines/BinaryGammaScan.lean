module

public import ConvexUnfolding.Machines.BinaryGammaWords
public import ConvexUnfolding.Machines.Arithmetic.BinaryTrim

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Nine-state gamma prefix/payload decoder. Its sole unary register counts
payload bits, while the decoded magnitude stays binary. Every malformed
word terminates within a linear instruction budget.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryGamma

open Complexity Complexity.StackProgram Complexity.StackWords BinaryArithmetic
open Complexity.StackMachine (set branch)

abbrev Store := StackMachine.Registers 6
abbrev source : Fin 7 := 0
abbrev counter : Fin 7 := 1
abbrev number : Fin 7 := 2
abbrev one : Fin 7 := 3
abbrev work : Fin 7 := 4
attribute [simp] source counter number one work

def raw : Program 6 (Fin 9) where
  start := 0
  code q := if q=0 then .pop source 7 1 2
    else if q=1 then .push counter true 0
    else if q=2 then .push number true 3
    else if q=3 then .pop counter 6 4 4
    else if q=4 then .pop source 7 5 8
    else if q=5 then .push number false 3
    else if q=6 then .halt true
    else if q=7 then .halt false
    else .push number true 3

def rawStore (r : Store) (v tail : Word) : Store :=
  set (set (set r source tail) counter []) number v

def RawResult (r : Store) (result : Option (Word × Word)) (decision : Bool) (out : Store) : Prop :=
  match result with
  | none => decision=false
  | some (v,tail) => decision=true ∧ out=rawStore r v tail

theorem rawStore_update (r : Store) (j : Fin 7) (w v tail : Word)
    (hj : j=source ∨ j=counter ∨ j=number) :
    rawStore (set r j w) v tail=rawStore r v tail := by
  rcases hj with rfl|rfl|rfl
  all_goals
    funext i
    by_cases h0 : i=source <;> by_cases h1 : i=counter <;> by_cases h2 : i=number <;>
      simp [rawStore,StackMachine.set,h0,h1,h2]

theorem rawResult_update (r : Store) (j : Fin 7) (w : Word)
    (hj : j=source ∨ j=counter ∨ j=number)
    (result : Option (Word × Word)) (decision : Bool) (out : Store) :
    RawResult (set r j w) result decision out ↔ RawResult r result decision out := by
  cases result with
  | none => rfl
  | some pair =>
    rcases pair with ⟨v,tail⟩
    simp only [RawResult,rawStore_update r j w v tail hj]

theorem rawStore_eq (r : Store) (v bits : Word)
    (hs : r source=bits) (hc : r counter=[]) (hv : r number=v) : rawStore r v bits=r := by
  unfold rawStore
  rw [←hs,set_unchanged,←hc,set_unchanged,←hv,set_unchanged]

/-- Counted payload reading. Even an oversized payload-length counter
halts after exhausting the remaining input; the numerical value is never
expanded into unary. -/
theorem read_runs (k : Nat) (acc bits : Word) (r : Store)
    (hs : r source=bits) (hc : r counter=List.replicate k true) (hv : r number=acc) :
    ∃t decision out, t≤3*bits.length+3 ∧ Exec raw 3 r t (decision,out) ∧
      RawResult r (readBinary k acc bits) decision out := by
  induction k generalizing acc bits r with
  | zero =>
    have hc' : r counter=[] := by simpa using hc
    have hset : set r counter []=r := by rw [←hc']; exact set_unchanged _ _
    refine ⟨2,true,r,by omega,?_,?_,⟩
    · apply Exec.next (q':=6) (r':=r)
      · simp [StackProgram.step,raw,hc',branch,hset]
      · exact .halt (by simp [StackProgram.step,raw])
    · exact ⟨rfl,(rawStore_eq r acc bits hs hc' hv).symm⟩
  | succ k ih =>
    let r₁ := set r counter (List.replicate k true)
    have hpop : StackProgram.step raw 3 r=.inr (4,r₁) := by
      simp [StackProgram.step,raw,hc,List.replicate_succ,branch,r₁]
    cases bits with
    | nil =>
      let r₂ := set r₁ source []
      refine ⟨3,false,r₂,by simp,?_,rfl⟩
      apply Exec.next hpop
      apply Exec.next (q':=7) (r':=r₂)
      · simp [StackProgram.step,raw,r₁,r₂,hs,branch]
      · exact .halt (by simp [StackProgram.step,raw])
    | cons b bs =>
      let r₂ := set r₁ source bs
      let r₃ := set r₂ number (b::acc)
      obtain ⟨t,decision,out,ht,he,hresult⟩ := ih (b::acc) bs r₃
        (by simp [r₃,r₂]) (by simp [r₃,r₂,r₁]) (by simp [r₃])
      have hresult' : RawResult r (readBinary (k+1) acc (b::bs)) decision out := by
        change RawResult r (readBinary k (b::acc) bs) decision out
        apply (rawResult_update r counter _ (Or.inr (Or.inl rfl)) _ _ _).mp
        apply (rawResult_update r₁ source _ (Or.inl rfl) _ _ _).mp
        exact (rawResult_update r₂ number _ (Or.inr (Or.inr rfl)) _ _ _).mp hresult
      refine ⟨t+3,decision,out,by simp only [List.length_cons]; omega,?_,hresult'⟩
      have hsteps : Exec raw 4 r₁ (t+2) (decision,out) := by
        cases b
        · apply Exec.next (q':=5) (r':=r₂)
          · simp [StackProgram.step,raw,r₁,r₂,hs,branch]
          · apply Exec.next (q':=3) (r':=r₃)
            · simp [StackProgram.step,raw,r₃,r₂,r₁,hv]
            · exact he
        · apply Exec.next (q':=8) (r':=r₂)
          · simp [StackProgram.step,raw,r₁,r₂,hs,branch]
          · apply Exec.next (q':=3) (r':=r₃)
            · simp [StackProgram.step,raw,r₃,r₂,r₁,hv]
            · exact he
      simpa only [Nat.add_assoc] using Exec.next hpop hsteps

/-- The complete raw gamma scanner on every word, with exact suffix and
binary magnitude on success and a proved rejection on every truncation. -/
theorem scan_runs (z : Nat) (bits : Word) (r : Store)
    (hs : r source=bits) (hc : r counter=List.replicate z true) (hv : r number=[]) :
    ∃t decision out, t≤3*bits.length+4 ∧ Exec raw raw.start r t (decision,out) ∧
      RawResult r (scanBinary z bits) decision out := by
  induction bits generalizing z r with
  | nil =>
    let out := set r source []
    refine ⟨2,false,out,by simp,?_,rfl⟩
    apply Exec.next (q':=7) (r':=out)
    · simp [StackProgram.step,raw,hs,branch,out]
    · exact .halt (by simp [StackProgram.step,raw])
  | cons b bs ih =>
    let r₁ := set r source bs
    cases b
    · let r₂ := set r₁ counter (List.replicate (z+1) true)
      obtain ⟨t,decision,out,ht,he,hresult⟩ := ih (z+1) r₂
        (by simp [r₂,r₁]) (by simp [r₂]) (by simp [r₂,r₁,hv])
      have hresult' : RawResult r (scanBinary z (false::bs)) decision out := by
        apply (rawResult_update r source _ (Or.inl rfl) _ _ _).mp
        exact (rawResult_update r₁ counter _ (Or.inr (Or.inl rfl)) _ _ _).mp hresult
      refine ⟨t+2,decision,out,by simp only [List.length_cons]; omega,?_,hresult'⟩
      apply Exec.next (q':=1) (r':=r₁)
      · simp [StackProgram.step,raw,hs,branch,r₁]
      · apply Exec.next (q':=0) (r':=r₂)
        · simp [StackProgram.step,raw,r₂,r₁,hc,List.replicate_succ]
        · exact he
    · let r₂ := set r₁ number [true]
      obtain ⟨t,decision,out,ht,he,hresult⟩ := read_runs z [true] bs r₂
        (by simp [r₂,r₁]) (by simp [r₂,r₁,hc]) (by simp [r₂])
      have hresult' : RawResult r (scanBinary z (true::bs)) decision out := by
        apply (rawResult_update r source _ (Or.inl rfl) _ _ _).mp
        exact (rawResult_update r₁ number _ (Or.inr (Or.inr rfl)) _ _ _).mp hresult
      refine ⟨t+2,decision,out,by simp only [List.length_cons]; omega,?_,hresult'⟩
      apply Exec.next (q':=2) (r':=r₁)
      · simp [StackProgram.step,raw,hs,branch,r₁]
      · apply Exec.next (q':=3) (r':=r₂)
        · simp [StackProgram.step,raw,r₂,r₁,hv]
        · exact he

end ConvexUnfolding.TargetRuntime.BinaryGamma
