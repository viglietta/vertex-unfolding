module

public import ConvexUnfolding.Machines.CountedPhases
import Lean.Elab.Tactic.Omega

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

The registered guessing machine creates exactly one distinct-instruction
branch per guessed bit word; its return traversal and continuation create no
extra branches. Both the empty guessed word and all tape boundaries are included.
-/

@[expose] public section

namespace ConvexUnfolding.MachineCounting

open Complexity Complexity.NTM
open ConvexUnfolding.CountingBridge

theorem guess_forward_count (B : NMachine) (tokens : Word) (acc rest : List Symbol) (fuel : Nat) :
    pathCount (seq guessMachine B) (tokens.length + fuel) (seqLeft guessMachine B 0)
      ⟨acc, tokens.map Symbol.bit ++ rest⟩ =
      sumWords tokens.length (fun gs => pathCount (seq guessMachine B) fuel
        (seqLeft guessMachine B 0) ⟨(gs.map Symbol.bit).reverse ++ acc, rest⟩) := by
  induction tokens generalizing acc with
  | nil => simp [sumWords]
  | cons b tokens ih =>
    let tape : Tape := ⟨acc, (b :: tokens).map Symbol.bit ++ rest⟩
    have hc (c : Bool) : (seq guessMachine B).code c (seqLeft guessMachine B 0) tape.read =
        .step (.bit c) .right (seqLeft guessMachine B 0) :=
      (seq_code_left guessMachine B c 0 tape.read).trans rfl
    have hn : (Instruction.step (.bit true) .right (seqLeft guessMachine B 0)) ≠
        Instruction.step (.bit false) .right (seqLeft guessMachine B 0) := by simp
    have hp := pathCount_two_steps (seq guessMachine B) (tokens.length + fuel)
      (seqLeft guessMachine B 0) (seqLeft guessMachine B 0) (seqLeft guessMachine B 0)
      tape (.bit false) (.bit true) .right .right (hc false) (hc true) hn
    have hlen : (b :: tokens).length + fuel = tokens.length + fuel + 1 := by simp; omega
    rw [hlen]
    change pathCount (seq guessMachine B) (tokens.length + fuel + 1) _ tape = _
    rw [hp]
    have hfalse : (tape.write (.bit false)).move .right =
        ⟨.bit false :: acc, tokens.map Symbol.bit ++ rest⟩ := rfl
    have htrue : (tape.write (.bit true)).move .right =
        ⟨.bit true :: acc, tokens.map Symbol.bit ++ rest⟩ := rfl
    rw [hfalse, htrue, ih, ih]
    simp only [List.length_cons, sumWords, List.map_cons, List.reverse_cons,
      List.append_assoc, List.singleton_append]

theorem guess_back_deterministic (B : NMachine) (L : List Symbol) :
    ∀ (ys : Word) (b : Bool) (right : List Symbol),
      DeterministicSteps (seq guessMachine B) (seqLeft guessMachine B 1)
        ⟨ys.map Symbol.bit ++ .sep :: L, .bit b :: right⟩ (ys.length + 1)
        (seqLeft guessMachine B 1) ⟨L, .sep :: (ys.reverse.map Symbol.bit ++ .bit b :: right)⟩
  | [], b, right => by
    have hc (c : Bool) : (seq guessMachine B).code c (seqLeft guessMachine B 1) (.bit b) =
        .step (.bit b) .left (seqLeft guessMachine B 1) :=
      (seq_code_left guessMachine B c 1 (.bit b)).trans rfl
    have hs := DeterministicSteps.step (N := seq guessMachine B)
      (t := ⟨[Symbol.sep] ++ L, .bit b :: right⟩) (hc false) ((hc true).trans (hc false).symm)
      (by simpa [Tape.write, Tape.move] using (DeterministicSteps.refl (N := seq guessMachine B)
            (seqLeft guessMachine B 1) (⟨L, .sep :: .bit b :: right⟩ : Tape)))
    simpa [Tape.write, Tape.move] using hs
  | y :: ys, b, right => by
    have hc (c : Bool) : (seq guessMachine B).code c (seqLeft guessMachine B 1) (.bit b) =
        .step (.bit b) .left (seqLeft guessMachine B 1) :=
      (seq_code_left guessMachine B c 1 (.bit b)).trans rfl
    have hr := guess_back_deterministic B L ys y (.bit b :: right)
    have hs := DeterministicSteps.step (N := seq guessMachine B)
      (t := ⟨(y :: ys).map Symbol.bit ++ .sep :: L, .bit b :: right⟩)
      (hc false) ((hc true).trans (hc false).symm)
      (by simpa [Tape.write, Tape.move] using hr)
    simpa [List.reverse_cons, List.append_assoc] using hs

theorem guess_return_deterministic (B : NMachine) (gs : Word) (L R : List Symbol) :
    DeterministicSteps (seq guessMachine B) (seqLeft guessMachine B 0)
      ⟨(gs.map Symbol.bit).reverse ++ .sep :: L, .sep :: R⟩ (gs.length + 1)
      (seqLeft guessMachine B 1) ⟨L, .sep :: (gs.map Symbol.bit ++ .sep :: R)⟩ := by
  have hc (c : Bool) : (seq guessMachine B).code c (seqLeft guessMachine B 0) .sep =
      .step .sep .left (seqLeft guessMachine B 1) :=
    (seq_code_left guessMachine B c 0 .sep).trans rfl
  cases hrev : gs.reverse with
  | nil =>
    have hg : gs = [] := List.reverse_eq_nil_iff.mp hrev
    subst gs
    exact DeterministicSteps.step (hc false) ((hc true).trans (hc false).symm)
      (by simpa [Tape.write, Tape.move] using (DeterministicSteps.refl (N := seq guessMachine B)
            (seqLeft guessMachine B 1) (⟨L, .sep :: .sep :: R⟩ : Tape)))
  | cons b ys =>
    have hg : gs = ys.reverse ++ [b] := by
      rw [← List.reverse_reverse gs, hrev]; simp
    have hmap : (gs.map Symbol.bit).reverse = .bit b :: ys.map Symbol.bit := by
      rw [← List.map_reverse, hrev]; rfl
    have hb := guess_back_deterministic B L ys b (.sep :: R)
    have hlen : gs.length = ys.length + 1 := by rw [hg]; simp
    rw [hlen]
    apply DeterministicSteps.step (hc false) ((hc true).trans (hc false).symm)
    rw [hmap, hg]
    simpa [Tape.write, Tape.move, List.append_assoc] using hb

theorem guess_return_count (B : NMachine) (gs : Word) (L R : List Symbol) (fuel : Nat) :
    pathCount (seq guessMachine B) (gs.length + 2 + fuel) (seqLeft guessMachine B 0)
      ⟨(gs.map Symbol.bit).reverse ++ .sep :: L, .sep :: R⟩ =
      pathCount B fuel B.start ⟨L, .sep :: (gs.map Symbol.bit ++ .sep :: R)⟩ := by
  have hr := (guess_return_deterministic B gs L R).count (fuel + 1)
  have hlen : gs.length + 2 + fuel = gs.length + 1 + (fuel + 1) := by omega
  rw [hlen, hr]
  let tape : Tape := ⟨L, .sep :: (gs.map Symbol.bit ++ .sep :: R)⟩
  have hc (c : Bool) : (seq guessMachine B).code c (seqLeft guessMachine B 1) tape.read =
      .step .sep .stay (seqRight guessMachine B B.start) :=
    (seq_code_left guessMachine B c 1 tape.read).trans rfl
  have hs := pathCount_deterministic_step (seq guessMachine B) fuel (seqLeft guessMachine B 1)
    (seqRight guessMachine B B.start) tape .sep .stay (hc false) ((hc true).trans (hc false).symm)
  exact hs.trans (pathCount_seqRight guessMachine B fuel B.start tape)

/-- All nondeterministic multiplicity is exactly the guessed word; the two
traversals and successful continuation contribute one path each. -/
theorem guess_block_count (B : NMachine) (tokens : Word) (L R : List Symbol) (fuel : Nat) :
    pathCount (seq guessMachine B) (2 * tokens.length + 2 + fuel) (seqLeft guessMachine B 0)
      ⟨.sep :: L, tokens.map Symbol.bit ++ .sep :: R⟩ =
      sumWords tokens.length (fun gs => pathCount B fuel B.start
        ⟨L, .sep :: (gs.map Symbol.bit ++ .sep :: R)⟩) := by
  rw [show 2 * tokens.length + 2 + fuel = tokens.length + (tokens.length + 2 + fuel) by omega,
    guess_forward_count]
  apply sumWords_congr
  intro gs hgs
  rw [← hgs]
  exact guess_return_count B gs L R fuel

end ConvexUnfolding.MachineCounting
