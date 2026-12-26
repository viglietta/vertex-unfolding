module

public import ConvexUnfolding.Input.HeaderPrefix
import Lean.Elab.Tactic.Omega

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Executed CNS-v1 magic and declared-certificate-length checking. The unary
declaration is compared with a copied certificate by individual pops, retaining
the original certificate, including bits of unused declared variables.
-/

@[expose] public section
namespace ConvexUnfolding.CNSVerifier.Full

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (set branch)

def unaryTail : Word → Word → Option Word
  | [],false::bits => some bits
  | _::xs,true::bits => unaryTail xs bits
  | _,_ => none

theorem unaryTail_correct (w bits tail : Word) : unaryTail w bits=some tail ↔
    bits=List.replicate w.length true++false::tail := by
  induction w generalizing bits with
  | nil =>
    cases bits with
    | nil => simp [unaryTail]
    | cons b bs => cases b <;> simp [unaryTail]
  | cons b w ih =>
    cases bits with
    | nil => simp [unaryTail,List.replicate_succ]
    | cons c bs => cases c <;> simp [unaryTail,List.replicate_succ,ih]

def compareUnary : Program 12 (Fin 5) where
  start := 0
  code q := if q=0 then .pop source 4 2 1
    else if q=1 then .pop work 4 0 0
    else if q=2 then .peek work 3 4 4
    else if q=3 then .halt true
    else .halt false

def UnaryResult (r : Store) (decision : Bool) (out : Store) : Prop :=
  match unaryTail (r work) (r source) with
  | none => decision=false
  | some tail => decision=true ∧ out=set (set r source tail) work []

theorem unary_update_eq (r : Store) (bs xs tail : Word) :
    set (set (set (set r source bs) work xs) source tail) work [] =
      set (set r source tail) work [] := by
  funext j
  by_cases hw : j=work
  · subst j; simp
  · by_cases hs : j=source
    · subst j; simp
    · simp [StackMachine.set,hw,hs]

theorem compareUnary_runs_aux (xs : Word) (r : Store) (hwork : r work=xs) :
    ∃ time decision out, time≤2*xs.length+3 ∧
      Exec compareUnary 0 r time (decision,out) ∧ UnaryResult r decision out := by
  induction xs generalizing r with
  | nil =>
    cases hr : r source with
    | nil =>
      have h1 : StackProgram.step compareUnary 0 r=.inr (4,set r source []) := by
        simp [StackProgram.step,compareUnary,hr,branch]
      exact ⟨2,false,set r source [],by simp,
        .next h1 (.halt (by simp [StackProgram.step,compareUnary])),by simp [UnaryResult,hwork,hr,unaryTail]⟩
    | cons b bs =>
      cases b with
      | false =>
        let r₁ := set r source bs
        have h1 : StackProgram.step compareUnary 0 r=.inr (2,r₁) := by
          simp [StackProgram.step,compareUnary,r₁,hr,branch]
        have h2 : StackProgram.step compareUnary 2 r₁=.inr (3,r₁) := by
          simp [StackProgram.step,compareUnary,r₁,hwork,branch]
        have hout : set r₁ work []=r₁ := by
          have hw : r₁ work=[] := by simp [r₁,hwork]
          rw [← hw]
          exact set_unchanged _ _
        refine ⟨3,true,r₁,by simp,.next h1 (.next h2 (.halt (by simp [StackProgram.step,compareUnary]))),?_⟩
        simpa [UnaryResult,hwork,hr,unaryTail,r₁] using And.intro (rfl : true=true) hout.symm
      | true =>
        let r₁ := set r source bs
        let r₂ := set r₁ work []
        have h1 : StackProgram.step compareUnary 0 r=.inr (1,r₁) := by
          simp [StackProgram.step,compareUnary,r₁,hr,branch]
        have h2 : StackProgram.step compareUnary 1 r₁=.inr (4,r₂) := by
          simp [StackProgram.step,compareUnary,r₁,r₂,hwork,branch]
        exact ⟨3,false,r₂,by simp,.next h1 (.next h2 (.halt (by simp [StackProgram.step,compareUnary]))),
          by simp [UnaryResult,hwork,hr,unaryTail]⟩
  | cons b xs ih =>
    cases hr : r source with
    | nil =>
      have h1 : StackProgram.step compareUnary 0 r=.inr (4,set r source []) := by
        simp [StackProgram.step,compareUnary,hr,branch]
      exact ⟨2,false,set r source [],by simp,
        .next h1 (.halt (by simp [StackProgram.step,compareUnary])),by simp [UnaryResult,hwork,hr,unaryTail]⟩
    | cons c bs =>
      cases c with
      | false =>
        let r₁ := set r source bs
        have h1 : StackProgram.step compareUnary 0 r=.inr (2,r₁) := by
          simp [StackProgram.step,compareUnary,r₁,hr,branch]
        have h2 : StackProgram.step compareUnary 2 r₁=.inr (4,r₁) := by
          cases b <;> simp [StackProgram.step,compareUnary,r₁,hwork,branch]
        exact ⟨3,false,r₁,by simp,
          .next h1 (.next h2 (.halt (by simp [StackProgram.step,compareUnary]))),by simp [UnaryResult,hwork,hr,unaryTail]⟩
      | true =>
        let r₁ := set r source bs
        let r₂ := set r₁ work xs
        have h1 : StackProgram.step compareUnary 0 r=.inr (1,r₁) := by
          simp [StackProgram.step,compareUnary,r₁,hr,branch]
        have h2 : StackProgram.step compareUnary 1 r₁=.inr (0,r₂) := by
          cases b <;> simp [StackProgram.step,compareUnary,r₁,r₂,hwork,branch]
        obtain ⟨time,decision,out,ht,he,hs⟩ := ih r₂ (by simp [r₂])
        refine ⟨time+1+1,decision,out,by simp only [List.length_cons]; omega,.next h1 (.next h2 he),?_⟩
        unfold UnaryResult at hs ⊢
        simp only [hwork,hr,unaryTail]
        have hwork₂ : r₂ work=xs := by simp [r₂]
        have hsource₂ : r₂ source=bs := by simp [r₂,r₁]
        rw [hwork₂,hsource₂] at hs
        cases hp : unaryTail xs bs with
        | none => simpa only [hp] using hs
        | some tail =>
          have hh : decision=true ∧ out=set (set r₂ source tail) work [] := by simpa only [hp] using hs
          exact ⟨hh.1,hh.2.trans (unary_update_eq r bs xs tail)⟩

theorem compareUnary_runs (r : Store) :
    ∃ time decision out, time≤2*(r work).length+3 ∧
      Exec compareUnary compareUnary.start r time (decision,out) ∧ UnaryResult r decision out :=
  compareUnary_runs_aux (r work) r rfl

abbrev HeaderLabel := Sum (PrefixLabel BinarySource.magic)
  (Sum (Sum Bool (Sum (Fin 4) (Fin 6))) (Fin 5))

def header : Program 12 HeaderLabel := seq (matchPrefix BinarySource.magic)
  (seq (copy certificate work scratch) compareUnary)

def headerEncoding : Encoding HeaderLabel := (prefixEncoding BinarySource.magic).sum
  (copyMapEncoding.sum (Encoding.fin 4))

def headerExpected (r : Store) : Option Word :=
  (stripPrefix BinarySource.magic (r source)).bind (unaryTail (r certificate))

def HeaderResult (r : Store) (decision : Bool) (out : Store) : Prop :=
  match headerExpected r with
  | none => decision=false
  | some tail => decision=true ∧ out=set (set r source tail) work []

theorem headerExpected_correct (r : Store) (tail : Word) :
    headerExpected r=some tail ↔
      r source=BinarySource.magic++List.replicate (r certificate).length true++false::tail := by
  constructor
  · intro h
    obtain ⟨rest,hp,hu⟩ := Option.bind_eq_some_iff.mp h
    have hp' := (stripPrefix_correct BinarySource.magic (r source) rest).mp hp
    have hu' := (unaryTail_correct (r certificate) rest tail).mp hu
    simpa only [hu',List.append_assoc] using hp'
  · intro h
    let rest := List.replicate (r certificate).length true++false::tail
    have hp : stripPrefix BinarySource.magic (r source)=some rest :=
      (stripPrefix_correct BinarySource.magic (r source) rest).mpr (by simpa [rest,List.append_assoc] using h)
    have hu : unaryTail (r certificate) rest=some tail :=
      (unaryTail_correct (r certificate) rest tail).mpr rfl
    simp [headerExpected,hp,hu]

def headerTime (r : Store) : Nat := 74+(r work).length+7*(r certificate).length

theorem header_runs (r : Store) (hscratch : r scratch=[]) :
    ∃ time decision out, time≤headerTime r ∧
      Exec header header.start r time (decision,out) ∧ HeaderResult r decision out := by
  obtain ⟨tp,dp,mid,htp,hp,hsp⟩ := matchPrefix_runs BinarySource.magic r
  rw [BinarySource.magic_length] at htp
  cases hs : stripPrefix BinarySource.magic (r source) with
  | none =>
    have hd : dp=false := by simpa [PrefixResult,hs] using hsp
    subst dp
    have he := exec_seq_failure (matchPrefix BinarySource.magic)
      (seq (copy certificate work scratch) compareUnary) hp
    exact ⟨tp,false,mid,by unfold headerTime; omega,he,by simp [HeaderResult,headerExpected,hs]⟩
  | some rest =>
    have hm : dp=true ∧ mid=set r source rest := by simpa [PrefixResult,hs] using hsp
    obtain ⟨rfl,rfl⟩ := hm
    let r₁ := set r source rest
    let r₂ := set r₁ work (r certificate)
    have hc := exec_copy certificate work scratch (by decide) (by decide) (by decide)
      r₁ (by simp [r₁,hscratch])
    have hcert : r₁ certificate=r certificate := by simp [r₁]
    have hwork : r₁ work=r work := by simp [r₁]
    rw [hcert,hwork] at hc
    obtain ⟨tu,decision,out,htu,hu,hsu⟩ := compareUnary_runs r₂
    have hwork₂ : r₂ work=r certificate := by simp [r₂]
    rw [hwork₂] at htu
    have he := exec_seq (matchPrefix BinarySource.magic)
      (seq (copy certificate work scratch) compareUnary) hp
      (exec_seq (copy certificate work scratch) compareUnary hc hu)
    refine ⟨tp+((r work).length+5*(r certificate).length+6+tu),decision,out,?_,he,?_⟩
    · unfold headerTime
      omega
    · unfold UnaryResult at hsu
      have hsource₂ : r₂ source=rest := by simp [r₂,r₁]
      rw [hwork₂,hsource₂] at hsu
      unfold HeaderResult headerExpected
      simp only [hs,Option.bind_some]
      cases htail : unaryTail (r certificate) rest with
      | none => simpa only [htail] using hsu
      | some tail =>
        have hh : decision=true ∧ out=set (set r₂ source tail) work [] := by simpa only [htail] using hsu
        exact ⟨hh.1,hh.2.trans (unary_update_eq r rest (r certificate) tail)⟩

end ConvexUnfolding.CNSVerifier.Full
