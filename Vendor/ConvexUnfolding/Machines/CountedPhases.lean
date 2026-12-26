module

public import ConvexUnfolding.Development.CanonicalChecker
import Lean.Elab.Tactic.Omega

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Counting algebra for actual registered machine instructions, tape equivalence,
deterministic phases, and the existing nondeterministic sequential constructor.
-/

@[expose] public section

namespace ConvexUnfolding.MachineCounting

open Complexity Complexity.NTM
open ConvexUnfolding.CountingBridge

theorem instruction_mapState_injective {m n : Nat} (f : Fin m → Fin n)
    (hf : ∀ a b, f a = f b → a = b) (a b : Instruction m) :
    a.mapState f = b.mapState f ↔ a = b := by
  constructor
  · intro h
    cases a with
    | halt d => cases b <;> simp_all [Instruction.mapState]
    | step s d q =>
      cases b with
      | halt e => simp [Instruction.mapState] at h
      | step s' d' q' =>
        have h' : s = s' ∧ d = d' ∧ f q = f q' := by simpa [Instruction.mapState] using h
        rcases h' with ⟨rfl, rfl, hq⟩
        rw [hf q q' hq]
  · rintro rfl; rfl

theorem instructionCount_mapState {m n : Nat} (f : Fin m → Fin n)
    (next : Fin n → Tape → Nat) (t : Tape) (inst : Instruction m) :
    instructionCount next t (inst.mapState f) =
      instructionCount (fun q t => next (f q) t) t inst := by
  cases inst <;> rfl

theorem instructionCount_congr {n : Nat} (f g : Fin n → Tape → Nat) (t : Tape)
    (hf : ∀ q t, f q t = g q t) (inst : Instruction n) :
    instructionCount f t inst = instructionCount g t inst := by
  cases inst with
  | halt b => rfl
  | step a d q => exact hf q ((t.write a).move d)

theorem pathCount_seqRight (A B : NMachine) (fuel : Nat)
    (q : Fin (B.states + 1)) (t : Tape) :
    pathCount (seq A B) fuel (seqRight A B q) t = pathCount B fuel q t := by
  have hi : ∀ a b, seqRight A B a = seqRight A B b → a = b := by
    intro a b h
    apply Fin.ext
    have hv := congrArg Fin.val h
    simp only [seqRight] at hv
    omega
  induction fuel generalizing q t with
  | zero => rfl
  | succ fuel ih =>
    have he : (seq A B).code true (seqRight A B q) t.read =
        (seq A B).code false (seqRight A B q) t.read ↔ B.code true q t.read = B.code false q t.read := by
      rw [seq_code_right, seq_code_right]
      exact instruction_mapState_injective (seqRight A B) hi _ _
    have hinst (c : Bool) :
        instructionCount (pathCount (seq A B) fuel) t ((seq A B).code c (seqRight A B q) t.read) =
          instructionCount (pathCount B fuel) t (B.code c q t.read) :=
      (congrArg (instructionCount (pathCount (seq A B) fuel) t)
        (seq_code_right A B c q t.read)).trans
        ((instructionCount_mapState (seqRight A B) (pathCount (seq A B) fuel) t _).trans
          (instructionCount_congr _ _ t ih _))
    by_cases hb : B.code true q t.read = B.code false q t.read
    · have hs := he.mpr hb
      simpa only [pathCount, hs, hb, ↓reduceIte, Nat.add_zero] using hinst false
    · have hs : (seq A B).code true (seqRight A B q) t.read ≠
          (seq A B).code false (seqRight A B q) t.read := fun h => hb (he.mp h)
      simp only [pathCount, hs, hb, ↓reduceIte]
      exact congr (congrArg Nat.add (hinst false)) (hinst true)

theorem pathCount_equivalent (N : NMachine) (fuel : Nat)
    (q : Fin (N.states + 1)) (t u : Tape) (he : t.Equivalent u) :
    pathCount N fuel q t = pathCount N fuel q u := by
  induction fuel generalizing q t u with
  | zero => rfl
  | succ fuel ih =>
    have hinst (inst : Instruction (N.states + 1)) :
        instructionCount (pathCount N fuel) t inst = instructionCount (pathCount N fuel) u inst := by
      cases inst with
      | halt b => rfl
      | step a d q' => exact ih q' _ _ ((he.write a).move d)
    rw [pathCount, pathCount, he.read]
    rw [hinst, hinst]

theorem pathCount_lift (D : Machine) (fuel : Nat) (q : Fin (D.states + 1)) (t : Tape) :
    pathCount (lift D) fuel q t =
      match Complexity.run D fuel ⟨q, t⟩ with
      | some (true, _) => 1
      | _ => 0 := by
  induction fuel generalizing q t with
  | zero => rfl
  | succ fuel ih =>
    simp only [pathCount, lift, ↓reduceIte, Nat.add_zero, Complexity.run]
    cases hc : D.code q t.read with
    | halt b => cases b <;> rfl
    | step a d q' => exact ih q' ((t.write a).move d)

theorem pathCount_lift_halted (D : Machine) (time fuel : Nat) (ht : time ≤ fuel)
    (q : Fin (D.states + 1)) (t : Tape) (b : Bool) (out : Tape)
    (hr : Complexity.run D time ⟨q, t⟩ = some (b, out)) :
    pathCount (lift D) fuel q t = if b then 1 else 0 := by
  rw [pathCount_lift, run_mono D ht _ _ hr]
  cases b <;> rfl

theorem pathCount_deterministic_step (N : NMachine) (fuel : Nat)
    (q q' : Fin (N.states + 1)) (t : Tape) (a : Symbol) (d : Move)
    (hc : N.code false q t.read = .step a d q')
    (he : N.code true q t.read = N.code false q t.read) :
    pathCount N (fuel + 1) q t = pathCount N fuel q' ((t.write a).move d) := by
  rw [pathCount, he, hc]
  simp only [↓reduceIte, Nat.add_zero, instructionCount]

theorem pathCount_two_steps (N : NMachine) (fuel : Nat)
    (q q₀ q₁ : Fin (N.states + 1)) (t : Tape) (a₀ a₁ : Symbol) (d₀ d₁ : Move)
    (h₀ : N.code false q t.read = .step a₀ d₀ q₀)
    (h₁ : N.code true q t.read = .step a₁ d₁ q₁)
    (hne : Instruction.step a₁ d₁ q₁ ≠ Instruction.step a₀ d₀ q₀) :
    pathCount N (fuel + 1) q t =
      pathCount N fuel q₀ ((t.write a₀).move d₀) +
      pathCount N fuel q₁ ((t.write a₁).move d₁) := by
  have hd : N.code true q t.read ≠ N.code false q t.read := by rw [h₀, h₁]; exact hne
  rw [pathCount, if_neg hd, h₀, h₁]
  rfl

inductive DeterministicSteps (N : NMachine) :
    Fin (N.states + 1) → Tape → Nat → Fin (N.states + 1) → Tape → Prop where
  | refl (q : Fin (N.states + 1)) (t : Tape) : DeterministicSteps N q t 0 q t
  | step {q q' q'' : Fin (N.states + 1)} {t t'' : Tape} {n : Nat} {a : Symbol} {d : Move}
      (hc : N.code false q t.read = .step a d q')
      (he : N.code true q t.read = N.code false q t.read)
      (rest : DeterministicSteps N q' ((t.write a).move d) n q'' t'') :
      DeterministicSteps N q t (n + 1) q'' t''

theorem DeterministicSteps.count {N : NMachine} {q q' : Fin (N.states + 1)}
    {t t' : Tape} {n : Nat} (h : DeterministicSteps N q t n q' t') (fuel : Nat) :
    pathCount N (n + fuel) q t = pathCount N fuel q' t' := by
  induction h with
  | refl => simp
  | @step q q' q'' t t'' n a d hc he rest ih =>
    rw [show n + 1 + fuel = (n + fuel) + 1 by omega, pathCount, he, hc]
    simpa only [↓reduceIte, Nat.add_zero, instructionCount] using ih

theorem DeterministicSteps.trans {N : NMachine} {q q' q'' : Fin (N.states + 1)}
    {t t' t'' : Tape} {n m : Nat} (h : DeterministicSteps N q t n q' t')
    (h' : DeterministicSteps N q' t' m q'' t'') :
    DeterministicSteps N q t (n + m) q'' t'' := by
  induction h with
  | refl => simpa only [Nat.zero_add] using h'
  | step hc he rest ih =>
    simpa only [Nat.add_right_comm] using DeterministicSteps.step hc he (ih h')

theorem pathCount_after_lift (D : Machine) (B : NMachine) (time : Nat)
    (q : Fin (D.states + 1)) (t out : Tape)
    (hr : Complexity.run D time ⟨q, t⟩ = some (true, out)) :
    ∃ off, off ≤ time ∧ ∀ fuel,
      pathCount (seq (lift D) B) (off + fuel) (seqLeft (lift D) B q) t =
        pathCount B fuel B.start (out.write out.read) := by
  induction time generalizing q t out with
  | zero => simp [Complexity.run] at hr
  | succ time ih =>
    cases hc : D.code q t.read with
    | halt b =>
      have heq : (b, t) = (true, out) := by simpa [Complexity.run, hc] using hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      refine ⟨1, by omega, ?_⟩
      intro fuel
      have hs : (seq (lift D) B).code true (seqLeft (lift D) B q) t.read =
          (seq (lift D) B).code false (seqLeft (lift D) B q) t.read :=
        (seq_code_left (lift D) B true q t.read).trans
          (seq_code_left (lift D) B false q t.read).symm
      have hcode : (seq (lift D) B).code false (seqLeft (lift D) B q) t.read =
          .step t.read .stay (seqRight (lift D) B B.start) :=
        (seq_code_left (lift D) B false q t.read).trans
          (congrArg (StackCompiler.continueInstruction (seqLeft (lift D) B)
            (seqRight (lift D) B B.start) t.read) hc)
      rw [Nat.add_comm 1 fuel]
      exact (pathCount_deterministic_step _ _ _ _ _ _ _ hcode hs).trans
        (pathCount_seqRight _ _ fuel _ _)
    | step a d q' =>
      have hn : Complexity.run D time ⟨q', (t.write a).move d⟩ = some (true, out) := by
        simpa [Complexity.run, hc] using hr
      obtain ⟨off, hoff, hcount⟩ := ih q' ((t.write a).move d) out hn
      refine ⟨off + 1, by omega, ?_⟩
      intro fuel
      have hs : (seq (lift D) B).code true (seqLeft (lift D) B q) t.read =
          (seq (lift D) B).code false (seqLeft (lift D) B q) t.read :=
        (seq_code_left (lift D) B true q t.read).trans
          (seq_code_left (lift D) B false q t.read).symm
      have hcode : (seq (lift D) B).code false (seqLeft (lift D) B q) t.read =
          .step a d (seqLeft (lift D) B q') :=
        (seq_code_left (lift D) B false q t.read).trans
          (congrArg (StackCompiler.continueInstruction (seqLeft (lift D) B)
            (seqRight (lift D) B B.start) t.read) hc)
      rw [show off + 1 + fuel = (off + fuel) + 1 by omega]
      exact (pathCount_deterministic_step _ _ _ _ _ _ _ hcode hs).trans (hcount fuel)

end ConvexUnfolding.MachineCounting
