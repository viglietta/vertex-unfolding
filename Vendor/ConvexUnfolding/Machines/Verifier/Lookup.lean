module

public import ConvexUnfolding.Machines.Verifier.GammaAdapter

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Literal evaluation checks the index against the full declared witness length.
An out-of-range negative literal is rejected, rather than evaluated at a
default false bit. Every index pop and certificate access is counted.
-/

@[expose] public section
namespace ConvexUnfolding.CNSVerifier.Full

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (set branch)

def literalValue (positive : Bool) (w : Word) (n : Nat) : Bool :=
  SAT.evalLiteral (MachineCounting.wordAssignment w) ⟨n,positive⟩

theorem literalValue_tail (positive : Bool) (w : Word) (n : Nat) :
    literalValue positive w.tail n=literalValue positive w (n+1) := by
  cases w <;> simp [literalValue,SAT.evalLiteral,MachineCounting.wordAssignment]

def lookupCore (positive : Bool) : Program 12 (Fin 6) where
  start := 0
  code q := if q=0 then .pop value 1 2 2
    else if q=1 then .peek work 5 (if positive then 4 else 3) (if positive then 3 else 4)
    else if q=2 then .pop work 5 0 0
    else if q=3 then .push flag true 4
    else if q=4 then .halt true
    else .halt false

theorem lookup_test (positive : Bool) (r : Store) (hw : r work≠[]) :
    Exec (lookupCore positive) 1 r (2+if literalValue positive (r work) 0 then 1 else 0)
      (true,set r flag (if literalValue positive (r work) 0 then true::r flag else r flag)) := by
  cases positive <;> cases hr : r work with
  | nil => exact False.elim (hw hr)
  | cons b tail =>
    cases b <;> simp [literalValue,SAT.evalLiteral,MachineCounting.wordAssignment]
    all_goals first
    | exact Exec.next (q':=4) (r':=r)
        (by simp [StackProgram.step,lookupCore,hr,branch])
        (.halt (by simp [StackProgram.step,lookupCore]))
    | exact Exec.next (q':=3) (r':=r)
        (by simp [StackProgram.step,lookupCore,hr,branch])
        (Exec.next (q':=4) (r':=set r flag (true::r flag))
          (by simp [StackProgram.step,lookupCore]) (.halt (by simp [StackProgram.step,lookupCore])))

def coreFinish (positive : Bool) (r : Store) (n : Nat) : Store :=
  set (set (set r value []) work ((r work).drop n)) flag
    (if literalValue positive (r work) n then true::r flag else r flag)

theorem coreFinish_step (positive : Bool) (r : Store) (n : Nat) :
    coreFinish positive (set (set r value (unary n)) work (r work).tail) n =
      coreFinish positive r (n+1) := by
  funext a
  by_cases hf : a=flag
  · subst a; simp [coreFinish,literalValue_tail]
  · by_cases hw : a=work
    · subst a; simp [coreFinish,List.drop_tail]
    · by_cases hv : a=value
      · subst a; simp [coreFinish]
      · simp [coreFinish,StackMachine.set,hf,hw,hv]

theorem lookupCore_success (positive : Bool) (n : Nat) (r : Store)
    (hn : r value=unary n) (hv : n<(r work).length) :
    Exec (lookupCore positive) 0 r (2*n+3+if literalValue positive (r work) n then 1 else 0)
      (true,coreFinish positive r n) := by
  change r 9=unary n at hn
  induction n generalizing r with
  | zero =>
    let r₁ := set r value []
    have hp : StackProgram.step (lookupCore positive) 0 r=.inr (1,r₁) := by
      simp [StackProgram.step,lookupCore,hn,branch,r₁]
    have hne : r₁ work≠[] := by
      intro hz
      have hh : r work=[] := by simpa [r₁] using hz
      simp [hh] at hv
    have ht:=lookup_test positive r₁ hne
    have hout : set r₁ flag (if literalValue positive (r₁ work) 0 then true::r₁ flag else r₁ flag)=
        coreFinish positive r 0 := by
      simp [coreFinish,r₁]
    rw [hout] at ht
    have hall:=Exec.next hp ht
    have hc : (2+if literalValue positive (r₁ work) 0 then 1 else 0)+1=
        2*0+3+if literalValue positive (r work) 0 then 1 else 0 := by simp [r₁]; omega
    rw [hc] at hall
    exact hall
  | succ n ih =>
    let r₁ := set r value (unary n)
    let r₂ := set r₁ work (r work).tail
    have hp : StackProgram.step (lookupCore positive) 0 r=.inr (2,r₁) := by
      simp [StackProgram.step,lookupCore,hn,unary,List.replicate_succ,branch,r₁]
    have hw : r work≠[] := by intro hh; simp [hh] at hv
    have hd : StackProgram.step (lookupCore positive) 2 r₁=.inr (0,r₂) := by
      cases hr : r work with
      | nil => exact False.elim (hw hr)
      | cons b tail => cases b <;> simp [StackProgram.step,lookupCore,r₁,r₂,hr,branch]
    have hrn : r₂ value=unary n := by simp [r₂,r₁]
    have hrl : n<(r₂ work).length := by simp only [r₂,StackMachine.set_same,List.length_tail]; omega
    have he:=ih r₂ hrl hrn
    have hout:=coreFinish_step positive r n
    change coreFinish positive r₂ n=coreFinish positive r (n+1) at hout
    rw [hout] at he
    have hval : literalValue positive (r₂ work) n=literalValue positive (r work) (n+1) := by
      simp [r₂,literalValue_tail]
    rw [hval] at he
    have hall:=Exec.next hp (Exec.next hd he)
    have hc : (2*n+3+(if literalValue positive (r work) (n+1) then 1 else 0))+1+1=
        2*(n+1)+3+(if literalValue positive (r work) (n+1) then 1 else 0) := by omega
    rw [hc] at hall
    exact hall

theorem lookupCore_failure (positive : Bool) (w : Word) (n : Nat) (r : Store)
    (hw : r work=w) (hn : r value=unary n) (hv : w.length≤n) :
    ∃ out, Exec (lookupCore positive) 0 r (2*w.length+3) (false,out) := by
  change r 4=w at hw
  change r 9=unary n at hn
  induction w generalizing n r with
  | nil =>
    cases n with
    | zero =>
      let r₁ := set r value []
      refine ⟨r₁,?_⟩
      exact Exec.next (q':=1) (r':=r₁) (by simp [StackProgram.step,lookupCore,hn,branch,r₁])
        (Exec.next (q':=5) (r':=r₁) (by simp [StackProgram.step,lookupCore,r₁,hw,branch])
          (.halt (by simp [StackProgram.step,lookupCore])))
    | succ n =>
      let r₁ := set r value (unary n)
      let r₂ := set r₁ work []
      refine ⟨r₂,?_⟩
      exact Exec.next (q':=2) (r':=r₁)
        (by simp [StackProgram.step,lookupCore,hn,unary,List.replicate_succ,branch,r₁])
        (Exec.next (q':=5) (r':=r₂) (by simp [StackProgram.step,lookupCore,r₁,r₂,hw,branch])
          (.halt (by simp [StackProgram.step,lookupCore])))
  | cons b w ih =>
    cases n with
    | zero => simp at hv
    | succ n =>
      let r₁ := set r value (unary n)
      let r₂ := set r₁ work w
      have hp : StackProgram.step (lookupCore positive) 0 r=.inr (2,r₁) := by
        simp [StackProgram.step,lookupCore,hn,unary,List.replicate_succ,branch,r₁]
      have hd : StackProgram.step (lookupCore positive) 2 r₁=.inr (0,r₂) := by
        cases b <;> simp [StackProgram.step,lookupCore,r₁,r₂,hw,branch]
      obtain ⟨out,he⟩:=ih n r₂ (by simpa using hv) (by simp [r₂]) (by simp [r₂,r₁])
      refine ⟨out,?_⟩
      simpa [List.length_cons,Nat.mul_add,Nat.add_assoc] using Exec.next hp (Exec.next hd he)

abbrev LookupLabel := Sum (Sum Bool (Sum (Fin 4) (Fin 6))) (Sum (Fin 6) Bool)
def lookup (positive : Bool) : Program 12 LookupLabel :=
  seq (copy certificate work scratch) (seq (lookupCore positive) (clear work))
def lookupEncoding : Encoding LookupLabel := copyMapEncoding.sum ((Encoding.fin 5).sum Encoding.bool)

def lookupFinish (positive : Bool) (n : Nat) (r : Store) : Store :=
  set (set (set r value []) work []) flag
    (if literalValue positive (r certificate) n then true::r flag else r flag)

def LookupResult (positive : Bool) (n : Nat) (r : Store) (b : Bool) (out : Store) : Prop :=
  if n<(r certificate).length then b=true ∧ out=lookupFinish positive n r else b=false

theorem lookup_runs (B : Nat) (positive : Bool) (n : Nat) (r : Store)
    (hn : r value=unary n) (hw : r work=[]) (hs : r scratch=[])
    (hnB : n≤B) (hcB : (r certificate).length≤B) :
    ∃ time b out, time≤10*B+20 ∧ Exec (lookup positive) (lookup positive).start r time (b,out) ∧
      LookupResult positive n r b out := by
  let r₁ := set r work (r certificate)
  have hcopy:=exec_copy certificate work scratch (by decide) (by decide) (by decide) r hs
  have hvalue : r₁ value=unary n := by simpa [r₁] using hn
  by_cases hv : n<(r certificate).length
  · have hcore:=lookupCore_success positive n r₁ hvalue (by simpa [r₁] using hv)
    have hclear:=exec_clear work (coreFinish positive r₁ n)
    have hout : set (coreFinish positive r₁ n) work []=lookupFinish positive n r := by
      funext a
      by_cases hf : a=flag
      · subst a; simp [coreFinish,lookupFinish,r₁]
      · by_cases hw' : a=work
        · subst a; simp [coreFinish,lookupFinish]
        · simp [coreFinish,lookupFinish,r₁,StackMachine.set,hf,hw']
    rw [hout] at hclear
    have hall:=exec_seq (copy certificate work scratch) (seq (lookupCore positive) (clear work)) hcopy
      (exec_seq (lookupCore positive) (clear work) hcore hclear)
    refine ⟨(r work).length+5*(r certificate).length+6+
      ((2*n+3+(if literalValue positive (r₁ work) n then 1 else 0))+
        ((coreFinish positive r₁ n work).length+2)),true,lookupFinish positive n r,?_,hall,?_⟩
    · simp only [hw,List.length_nil,coreFinish,StackMachine.set_other _ (by decide : work≠flag),
        StackMachine.set_same,r₁,List.length_drop]
      split <;> omega
    · simp [LookupResult,hv]
  · have hbad : (r certificate).length≤n := by omega
    obtain ⟨out,hcore⟩:=lookupCore_failure positive (r certificate) n r₁ (by simp [r₁]) hvalue hbad
    have hfail:=exec_seq_failure (lookupCore positive) (clear work) hcore
    have hall:=exec_seq (copy certificate work scratch) (seq (lookupCore positive) (clear work)) hcopy hfail
    refine ⟨(r work).length+5*(r certificate).length+6+(2*(r certificate).length+3),false,out,?_,hall,?_⟩
    · simp only [hw,List.length_nil]; omega
    · simp [LookupResult,hv]

end ConvexUnfolding.CNSVerifier.Full
