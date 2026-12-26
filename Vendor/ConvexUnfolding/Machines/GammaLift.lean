module

public import ConvexUnfolding.Machines.GammaTotal
import Lean.Elab.Tactic.Omega

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Exact counted register renaming for finite stack programs, with a frame
theorem for all registers outside the image. This permits the six-register
gamma decoder to be embedded in a complete CNS parser without changing it.
-/

@[expose] public section

namespace ConvexUnfolding.CNSVerifier

open Complexity Complexity.StackProgram
open Complexity.StackMachine (Registers set branch)

def pull {a b : Nat} (embedding : Fin (a+1) → Fin (b+1)) (r : Registers b) : Registers a :=
  fun i => r (embedding i)

def Frame {a b : Nat} (embedding : Fin (a+1) → Fin (b+1))
    (before after : Registers b) : Prop :=
  ∀ j, (∀ i, embedding i≠j) → after j=before j

theorem Frame.refl {a b : Nat} (embedding : Fin (a+1) → Fin (b+1)) (r : Registers b) :
    Frame embedding r r := by intro j _; rfl

theorem Frame.trans {a b : Nat} {embedding : Fin (a+1) → Fin (b+1)}
    {first middle last : Registers b} (h : Frame embedding first middle)
    (h' : Frame embedding middle last) : Frame embedding first last := by
  intro j hj
  exact (h' j hj).trans (h j hj)

def liftOp {a b : Nat} {L : Type} (embedding : Fin (a+1) → Fin (b+1)) : Op a L → Op b L
  | .halt d => .halt d
  | .goto q => .goto q
  | .push i v q => .push (embedding i) v q
  | .pop i e z o => .pop (embedding i) e z o
  | .peek i e z o => .peek (embedding i) e z o

def liftProgram {a b : Nat} {L : Type} (embedding : Fin (a+1) → Fin (b+1))
    (p : Program a L) : Program b L where
  start := p.start
  code q := liftOp embedding (p.code q)

theorem pull_set {a b : Nat} (embedding : Fin (a+1) → Fin (b+1))
    (hinj : Function.Injective embedding) (r : Registers b) (i : Fin (a+1)) (w : Word) :
    pull embedding (set r (embedding i) w)=set (pull embedding r) i w := by
  funext j
  by_cases he : j=i
  · subst j; simp [pull]
  · have hne : embedding j≠embedding i := fun h => he (hinj h)
    simp [pull,StackMachine.set,he,hne]

theorem frame_set {a b : Nat} (embedding : Fin (a+1) → Fin (b+1))
    (r : Registers b) (i : Fin (a+1)) (w : Word) : Frame embedding r (set r (embedding i) w) := by
  intro j hj
  simp [StackMachine.set,Ne.symm (hj i)]

theorem step_lift_next {a b : Nat} {L : Type}
    (embedding : Fin (a+1) → Fin (b+1)) (hinj : Function.Injective embedding)
    (p : Program a L) (q q' : L) (high : Registers b) (low' : Registers a)
    (hs : StackProgram.step p q (pull embedding high)=.inr (q',low')) :
    ∃ high', StackProgram.step (liftProgram embedding p) q high=.inr (q',high') ∧
      pull embedding high'=low' ∧ Frame embedding high high' := by
  cases hc : p.code q with
  | halt d => simp [StackProgram.step,hc] at hs
  | goto next =>
    have he : next=q' ∧ pull embedding high=low' := by simpa [StackProgram.step,hc] using hs
    rcases he with ⟨rfl,rfl⟩
    exact ⟨high,by simp [StackProgram.step,liftProgram,liftOp,hc],rfl,Frame.refl _ _⟩
  | push i v next =>
    have he : next=q' ∧ set (pull embedding high) i (v::high (embedding i))=low' := by
      simpa [StackProgram.step,hc,pull] using hs
    rcases he with ⟨rfl,rfl⟩
    exact ⟨set high (embedding i) (v::high (embedding i)),
      by simp [StackProgram.step,liftProgram,liftOp,hc],pull_set embedding hinj high i _,frame_set _ _ _ _⟩
  | pop i e z o =>
    have he : branch (high (embedding i)) e z o=q' ∧
        set (pull embedding high) i (high (embedding i)).tail=low' := by
      simpa [StackProgram.step,hc,pull] using hs
    rcases he with ⟨rfl,rfl⟩
    exact ⟨set high (embedding i) (high (embedding i)).tail,
      by simp [StackProgram.step,liftProgram,liftOp,hc],pull_set embedding hinj high i _,frame_set _ _ _ _⟩
  | peek i e z o =>
    have he : branch (high (embedding i)) e z o=q' ∧ pull embedding high=low' := by
      simpa [StackProgram.step,hc,pull] using hs
    rcases he with ⟨rfl,rfl⟩
    exact ⟨high,by simp [StackProgram.step,liftProgram,liftOp,hc],rfl,Frame.refl _ _⟩

theorem step_lift_halt {a b : Nat} {L : Type}
    (embedding : Fin (a+1) → Fin (b+1)) (p : Program a L) (q : L)
    (high : Registers b) (result : Bool × Registers a)
    (hs : StackProgram.step p q (pull embedding high)=.inl result) :
    StackProgram.step (liftProgram embedding p) q high=.inl (result.1,high) ∧
      pull embedding high=result.2 := by
  cases hc : p.code q with
  | halt d =>
    have he : (d,pull embedding high)=result := by simpa [StackProgram.step,hc] using hs
    rw [← he]
    exact ⟨by simp [StackProgram.step,liftProgram,liftOp,hc],rfl⟩
  | goto next => simp [StackProgram.step,hc] at hs
  | push i v next => simp [StackProgram.step,hc] at hs
  | pop i e z o => simp [StackProgram.step,hc] at hs
  | peek i e z o => simp [StackProgram.step,hc] at hs

theorem lift_exec {a b : Nat} {L : Type}
    (embedding : Fin (a+1) → Fin (b+1)) (hinj : Function.Injective embedding)
    {p : Program a L} {q : L} {low : Registers a} {time : Nat} {result : Bool × Registers a}
    (he : Exec p q low time result) (high : Registers b) (hlow : pull embedding high=low) :
    ∃ out, Exec (liftProgram embedding p) q high time (result.1,out) ∧
      pull embedding out=result.2 ∧ Frame embedding high out := by
  induction he generalizing high with
  | halt hs =>
    rw [← hlow] at hs
    obtain ⟨hh,hout⟩ := step_lift_halt embedding p _ high _ hs
    exact ⟨high,.halt hh,hout,Frame.refl _ _⟩
  | next hs rest ih =>
    rw [← hlow] at hs
    obtain ⟨middle,hm,hl,hf⟩ := step_lift_next embedding hinj p _ _ high _ hs
    obtain ⟨out,he,ho,hframe⟩ := ih middle hl
    exact ⟨out,.next hm he,ho,hf.trans hframe⟩

/-- A fully framed use of the actual decoder in any larger register store.
The same counted clock holds and no outside register is changed. -/
theorem decodeBounded_runs_lifted {k : Nat} (embedding : Fin 6 → Fin (k+1))
    (hinj : Function.Injective embedding) (bound : Nat) (bits : Word)
    (high : Registers k) (hstart : pull embedding high=regs bits [] [] (unary bound) [] []) :
    ∃ time decision out,
      time≤2*bits.length+2+(bits.length+1)*stepCost bound ∧
      Exec (liftProgram embedding decoder) 0 high time (decision,out) ∧
      DecodeResult bound (decodeBounded bound bits) decision (pull embedding out) ∧
      Frame embedding high out := by
  obtain ⟨time,decision,lowout,ht,he,hs⟩ := decodeBounded_runs bound bits
  obtain ⟨out,ho,hpull,hframe⟩ := lift_exec embedding hinj he high hstart
  refine ⟨time,decision,out,ht,ho,?_,hframe⟩
  simpa only [hpull] using hs

end ConvexUnfolding.CNSVerifier
