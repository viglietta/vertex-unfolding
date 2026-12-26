module

public import ConvexUnfolding.Development.CanonicalGuessCode
import Lean.Elab.Tactic.Omega

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

An actual finite-control linear-time guard for the unique padded guess code.
On success it consumes the source stack and retains its exact reversal in a
scratch stack, permitting the original certificate checker to run unchanged.
-/

@[expose] public section

namespace ConvexUnfolding.MachineCounting

open Complexity Complexity.StackProgram
open Complexity.StackMachine (Registers set branch)

def codeGuard {k : Nat} (src dst : Fin (k + 1)) : Program k (Fin 9) where
  start := 0
  code q := if q = 0 then .pop src 1 2 3
    else if q = 1 then .halt true
    else if q = 2 then .push dst false 6
    else if q = 3 then .push dst true 4
    else if q = 4 then .pop src 8 5 7
    else if q = 5 then .push dst false 0
    else if q = 6 then .pop src 1 2 8
    else if q = 7 then .push dst true 0
    else .halt false

def guardAdvance {k : Nat} (src dst : Fin (k + 1)) (r : Registers k)
    (b : Bool) (rest : Word) : Registers k := set (set r src rest) dst (b :: r dst)

def guardOutput {k : Nat} (src dst : Fin (k + 1)) (r : Registers k) (g : Word) :
    Registers k := set (set r src []) dst (g.reverse ++ r dst)

theorem guardOutput_cons {k : Nat} (src dst : Fin (k + 1)) (hne : src ≠ dst)
    (r : Registers k) (b : Bool) (g : Word) :
    guardOutput src dst (guardAdvance src dst r b g) g = guardOutput src dst r (b :: g) := by
  funext j
  by_cases hj : j = dst
  · subst j
    simp [guardOutput, guardAdvance, List.reverse_cons, List.append_assoc]
  · by_cases hs : j = src
    · subst j
      simp [guardOutput, guardAdvance, hne]
    · simp [guardOutput, guardAdvance, StackMachine.set, hj, hs]

theorem codeGuard_zeros {k : Nat} (src dst : Fin (k + 1)) (hne : src ≠ dst)
    (g : Word) (r : Registers k) (hr : r src = g) :
    ∃ time r', time ≤ 2 * g.length + 2 ∧
      Exec (codeGuard src dst) 6 r time (g.all (fun b => !b), r') ∧
      (g.all (fun b => !b) = true → r' = guardOutput src dst r g) := by
  induction g generalizing r with
  | nil =>
    refine ⟨2, set r src [], by simp, .next (q' := 1) (r' := set r src []) ?_ (.halt ?_), ?_⟩
    · simp [StackProgram.step, codeGuard, hr, branch]
    · simp [StackProgram.step, codeGuard]
    · intro _
      simp only [guardOutput, List.reverse_nil, List.nil_append]
      exact (NTM.set_set_same_value r src dst hne []).symm
  | cons b g ih =>
    cases b with
    | true =>
      refine ⟨2, set r src g, by simp, .next (q' := 8) (r' := set r src g) ?_ (.halt ?_), ?_⟩
      · simp [StackProgram.step, codeGuard, hr, branch]
      · simp [StackProgram.step, codeGuard]
      · simp
    | false =>
      let r₂ := guardAdvance src dst r false g
      obtain ⟨time, r', ht, he, hout⟩ := ih r₂ (by simp [r₂, guardAdvance, hne])
      refine ⟨time + 2, r', by simp only [List.length_cons]; omega, ?_, ?_⟩
      · have hs : StackProgram.step (codeGuard src dst) 6 r = .inr (2, set r src g) := by
          simp [StackProgram.step, codeGuard, hr, branch]
        have hp : StackProgram.step (codeGuard src dst) 2 (set r src g) = .inr (6, r₂) := by
          simp [StackProgram.step, codeGuard, r₂, guardAdvance, Ne.symm hne]
        simpa using Exec.next hs (Exec.next hp he)
      · intro hg
        rw [hout (by simpa using hg)]
        exact guardOutput_cons src dst hne r false g

theorem codeGuard_exec {k : Nat} (src dst : Fin (k + 1)) (hne : src ≠ dst) :
    ∀ (g : Word) (r : Registers k), r src = g →
      ∃ time r', time ≤ 2 * g.length + 2 ∧
        Exec (codeGuard src dst) 0 r time (canonicalCode g, r') ∧
        (canonicalCode g = true → r' = guardOutput src dst r g)
  | [], r, hr => by
    refine ⟨2, set r src [], by simp, .next (q' := 1) (r' := set r src []) ?_ (.halt ?_), ?_⟩
    · simp [StackProgram.step, codeGuard, hr, branch]
    · simp [StackProgram.step, codeGuard, canonicalCode]
    · intro _
      simp only [guardOutput, List.reverse_nil, List.nil_append]
      exact (NTM.set_set_same_value r src dst hne []).symm
  | false :: rest, r, hr => by
    let r₂ := guardAdvance src dst r false rest
    obtain ⟨time, r', ht, he, hout⟩ := codeGuard_zeros src dst hne rest r₂
      (by simp [r₂, guardAdvance, hne])
    refine ⟨time + 2, r', by simp only [List.length_cons]; omega, ?_, ?_⟩
    · have hs : StackProgram.step (codeGuard src dst) 0 r = .inr (2, set r src rest) := by
        simp [StackProgram.step, codeGuard, hr, branch]
      have hp : StackProgram.step (codeGuard src dst) 2 (set r src rest) = .inr (6, r₂) := by
        simp [StackProgram.step, codeGuard, r₂, guardAdvance, Ne.symm hne]
      simpa [canonicalCode] using Exec.next hs (Exec.next hp he)
    · intro hg
      rw [hout hg]
      exact guardOutput_cons src dst hne r false rest
  | [true], r, hr => by
    let r₁ := set r src []
    let r₂ := set r₁ dst (true :: r dst)
    refine ⟨4, set r₂ src [], by simp, ?_, by simp [canonicalCode]⟩
    refine .next (q' := 3) (r' := r₁) ?_ (.next (q' := 4) (r' := r₂) ?_
      (.next (q' := 8) (r' := set r₂ src []) ?_ (.halt ?_)))
    · simp [StackProgram.step, codeGuard, r₁, hr, branch]
    · simp [StackProgram.step, codeGuard, r₂, r₁, Ne.symm hne]
    · simp [StackProgram.step, codeGuard, r₂, r₁, hne, branch]
    · simp [StackProgram.step, codeGuard, canonicalCode]
  | true :: b :: rest, r, hr => by
    let r₁ := guardAdvance src dst r true (b :: rest)
    let r₂ := guardAdvance src dst r₁ b rest
    obtain ⟨time, r', ht, he, hout⟩ := codeGuard_exec src dst hne rest r₂
      (by simp [r₂, guardAdvance, hne])
    refine ⟨time + 4, r', by simp only [List.length_cons]; omega, ?_, ?_⟩
    · have h0 : StackProgram.step (codeGuard src dst) 0 r = .inr (3, set r src (b :: rest)) := by
        simp [StackProgram.step, codeGuard, hr, branch]
      have h3 : StackProgram.step (codeGuard src dst) 3 (set r src (b :: rest)) = .inr (4, r₁) := by
        simp [StackProgram.step, codeGuard, r₁, guardAdvance, Ne.symm hne]
      have h4 : StackProgram.step (codeGuard src dst) 4 r₁ =
          .inr ((if b then 7 else 5), set r₁ src rest) := by
        cases b <;> simp [StackProgram.step, codeGuard, r₁, guardAdvance, hne, branch]
      have hp : StackProgram.step (codeGuard src dst) (if b then 7 else 5) (set r₁ src rest) =
          .inr (0, r₂) := by
        cases b <;> simp [StackProgram.step, codeGuard, r₂, guardAdvance, Ne.symm hne]
      simpa [canonicalCode, Nat.add_assoc] using Exec.next h0 (Exec.next h3 (Exec.next h4 (Exec.next hp he)))
    · intro hg
      rw [hout hg, guardOutput_cons src dst hne r₁ b rest,
        guardOutput_cons src dst hne r true (b :: rest)]

end ConvexUnfolding.MachineCounting
