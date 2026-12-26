module

public import ConvexUnfolding.Machines.RegisteredPairMaps

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Concrete finite Boolean control for signed rational arithmetic. Each test
peeks at the first bit of two decoded fields, with an absent bit interpreted
as false, then clears and emits the one-bit answer. No unbounded predicate
is installed in a controller instruction.
-/

@[expose] public section
namespace ConvexUnfolding.SectionE.RegisteredBooleanWords

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (set)
open ConvexUnfolding.TargetRuntime.BinaryArithmetic

def test (truth : Bool → Bool → Bool) : Program 6 (Fin 5) where
  start := 0
  code := fun q =>
    if q=0 then .peek 0 1 1 2
    else if q=1 then .peek 1 (if truth false false then 4 else 3)
      (if truth false false then 4 else 3) (if truth false true then 4 else 3)
    else if q=2 then .peek 1 (if truth true false then 4 else 3)
      (if truth true false then 4 else 3) (if truth true true then 4 else 3)
    else if q=3 then .halt false else .halt true

theorem test_runs (truth : Bool → Bool → Bool) (a b : Word) :
    Exec (test truth) (test truth).start (StackPair.unpacked a b) 3
      (truth (a.headD false) (b.headD false),StackPair.unpacked a b) := by
  let r := StackPair.unpacked a b
  have h1 : StackProgram.step (test truth) 0 r=.inr ((if a.headD false then 2 else 1),r) := by
    cases a with
    | nil => simp [StackProgram.step,test,r,StackPair.unpacked,StackPair.input,StackMachine.branch]
    | cons x xs => cases x <;>
        simp [StackProgram.step,test,r,StackPair.unpacked,StackPair.input,StackMachine.branch]
  have h2 : StackProgram.step (test truth) (if a.headD false then 2 else 1) r=
      .inr ((if truth (a.headD false) (b.headD false) then 4 else 3),r) := by
    cases a with
    | nil => cases b with
      | nil => simp [StackProgram.step,test,r,StackPair.unpacked,StackPair.input,StackPair.certificate,StackMachine.branch]
      | cons y ys => cases y <;>
          simp [StackProgram.step,test,r,StackPair.unpacked,StackPair.input,StackPair.certificate,StackMachine.branch]
    | cons x xs => cases x <;> cases b with
      | nil => simp [StackProgram.step,test,r,StackPair.unpacked,StackPair.input,StackPair.certificate,StackMachine.branch]
      | cons y ys => cases y <;>
          simp [StackProgram.step,test,r,StackPair.unpacked,StackPair.input,StackPair.certificate,StackMachine.branch]
  have h3 : StackProgram.step (test truth) (if truth (a.headD false) (b.headD false) then 4 else 3) r=
      .inl (truth (a.headD false) (b.headD false),r) := by
    cases truth (a.headD false) (b.headD false) <;> simp [StackProgram.step,test]
  exact Exec.next h1 (Exec.next h2 (Exec.halt h3))

def emit (bit : Bool) := seq (clear (0:Fin 7)) (push (0:Fin 7) bit)
def emitEncoding := Encoding.bool.sum Encoding.bool

theorem emit_runs (bit : Bool) (r : StackPair.R) :
    Exec (emit bit) (emit bit).start r ((r 0).length+4) (true,set r 0 [bit]) := by
  have hclear := exec_clear (0:Fin 7) r
  have hpush := exec_push (0:Fin 7) bit (set r 0 [])
  have hall := exec_seq _ _ hclear hpush
  simpa [emit,seq,clear,push,StackWords.set_overwrite,Nat.add_assoc] using hall

def program (truth : Bool → Bool → Bool) :=
  StackThreeSAT.branchResult (test truth) (emit true) (emit false)
def encoding := (Encoding.fin 4).sum (emitEncoding.sum emitEncoding)
def bound (L : Nat) := L+7

theorem program_runs (truth : Bool → Bool → Bool) (L : Nat) (a b : Word)
    (hlen : a.length+b.length≤L) :
    ∃t out, t≤bound L ∧ Exec (program truth) (program truth).start (StackPair.unpacked a b)
      t (true,out) ∧ out 0=[truth (a.headD false) (b.headD false)] := by
  have ht := test_runs truth a b
  cases hv : truth (a.headD false) (b.headD false) with
  | false =>
    have ht' : Exec (test truth) (test truth).start (StackPair.unpacked a b) 3
        (false,StackPair.unpacked a b) := by simpa only [hv] using ht
    have he := emit_runs false (StackPair.unpacked a b)
    have hall := StackThreeSAT.exec_branchResult_false (test truth) (emit true) (emit false) ht' he
    exact ⟨3+((StackPair.unpacked a b) 0).length+4,set (StackPair.unpacked a b) 0 [false],
      by simp [bound,StackPair.unpacked,StackPair.input]; omega,
      by simpa only [program,StackThreeSAT.branchResult,Nat.add_assoc] using hall,by simp⟩
  | true =>
    have ht' : Exec (test truth) (test truth).start (StackPair.unpacked a b) 3
        (true,StackPair.unpacked a b) := by simpa only [hv] using ht
    have he := emit_runs true (StackPair.unpacked a b)
    have hall := StackThreeSAT.exec_branchResult_true (test truth) (emit true) (emit false) ht' he
    exact ⟨3+((StackPair.unpacked a b) 0).length+4,set (StackPair.unpacked a b) 0 [true],
      by simp [bound,StackPair.unpacked,StackPair.input]; omega,
      by simpa only [program,StackThreeSAT.branchResult,Nat.add_assoc] using hall,by simp⟩

def word (truth : Bool → Bool → Bool) : Word → Word :=
  PairArithmetic.wordFunction (fun a b => [truth (a.headD false) (b.headD false)])

@[simp] theorem word_pair (truth : Bool → Bool → Bool) (a b : Word) :
    word truth (pairWords a b)=[truth (a.headD false) (b.headD false)] := by simp [word]

theorem word_polyTime (truth : Bool → Bool → Bool) : PolyTime (word truth) :=
  PairArithmetic.wordFunction_polyTime (program truth) encoding _ bound
    (PolynomialBound.identity.add (PolynomialBound.constant 7)) (program_runs truth)

theorem word_malformed (truth : Bool → Bool → Bool) (w : Word) (h : StackPair.decodePair w=none) :
    word truth w=[] := by simp [word,PairArithmetic.wordFunction,h]

def combine (truth : Bool → Bool → Bool) (f g : Word → Word) (w : Word) :=
  word truth (RegisteredPairMaps.pairWith f g w)

theorem combine_polyTime (truth : Bool → Bool → Bool) (f g : Word → Word)
    (hf : PolyTime f) (hg : PolyTime g) : PolyTime (combine truth f g) :=
  (word_polyTime truth).comp (RegisteredPairMaps.pairWith_polyTime f g hf hg)

theorem combine_spec (truth : Bool → Bool → Bool) (f g : Word → Word) (w : Word) :
    combine truth f g w=[truth ((f w).headD false) ((g w).headD false)] := by
  simp [combine,RegisteredPairMaps.pairWith]

def emptyWord (_ : Word) : Word := []

theorem emptyWord_polyTime : PolyTime emptyWord := by
  have hrun : ∀L a b, a.length+b.length≤L →
      ∃t out, t≤L+2 ∧ Exec (clear (0:Fin 7)) false (StackPair.unpacked a b) t (true,out) ∧
        out 0=[] := by
    intro L a b hlen
    exact ⟨a.length+2,set (StackPair.unpacked a b) 0 [],by omega,
      by simpa [StackPair.unpacked,StackPair.input] using exec_clear (0:Fin 7) (StackPair.unpacked a b),
      by simp⟩
  have hp := PairArithmetic.wordFunction_polyTime (clear (0:Fin 7)) Encoding.bool
    (fun _ _ => []) (fun L => L+2)
    (PolynomialBound.identity.add (PolynomialBound.constant 2)) hrun
  have he : PairArithmetic.wordFunction (fun _ _ => [])=emptyWord := by
    funext w
    cases h : StackPair.decodePair w <;> simp [PairArithmetic.wordFunction,emptyWord,h]
  rw [he] at hp
  exact hp

end ConvexUnfolding.SectionE.RegisteredBooleanWords
