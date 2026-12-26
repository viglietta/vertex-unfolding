module

public import ConvexUnfolding.Formula.TraceVerifier
public import ConvexUnfolding.Machines.CanonicalRuns
import Lean.Elab.Tactic.Omega

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Numerical multiplicity of accepted canonical traces. This is the actual finite
tree of distinct registered machine instructions, including early halts. Its
leaves are counted exactly once by the concrete trace verifier.
-/

@[expose] public section

namespace ConvexUnfolding.MachineCounting

open Complexity
open ConvexUnfolding.CountingBridge

/-- Sum over every binary word of length at most `bound`, once each. -/
def sumBounded : Nat → (Word → Nat) → Nat
  | 0, f => f []
  | n + 1, f => f [] + sumBounded n (fun w => f (false :: w)) +
      sumBounded n (fun w => f (true :: w))

def countBounded (bound : Nat) (check : Word → Bool) : Nat :=
  sumBounded bound (fun w => if check w then 1 else 0)

@[simp] theorem sumBounded_zero (bound : Nat) : sumBounded bound (fun _ => 0) = 0 := by
  induction bound with
  | zero => rfl
  | succ bound ih => simp [sumBounded, ih]

theorem sumBounded_congr (bound : Nat) (f g : Word → Nat)
    (h : ∀ w, w.length ≤ bound → f w = g w) : sumBounded bound f = sumBounded bound g := by
  induction bound generalizing f g with
  | zero => exact h [] (by simp)
  | succ bound ih =>
    rw [sumBounded, sumBounded, h [] (by simp)]
    rw [ih (fun w => f (false :: w)) (fun w => g (false :: w))
      (by intro w hw; apply h; simp only [List.length_cons]; omega)]
    rw [ih (fun w => f (true :: w)) (fun w => g (true :: w))
      (by intro w hw; apply h; simp only [List.length_cons]; omega)]

@[simp] theorem countBounded_false (bound : Nat) : countBounded bound (fun _ => false) = 0 := by
  simp [countBounded]

theorem countBounded_succ (bound : Nat) (check : Word → Bool) :
    countBounded (bound + 1) check = (if check [] then 1 else 0) +
      countBounded bound (fun w => check (false :: w)) +
      countBounded bound (fun w => check (true :: w)) := rfl

@[simp] theorem countBounded_isEmpty (bound : Nat) :
    countBounded bound (fun w => w.isEmpty) = 1 := by
  cases bound with
  | zero => rfl
  | succ n => simp [countBounded_succ]

def traceInstruction (M : NMachine) (cs : Word) (t : Tape) :
    Instruction (M.states + 1) → Bool
  | .halt b => b && cs.isEmpty
  | .step a d q => traceAccept M cs q ((t.write a).move d)

theorem traceAccept_false (M : NMachine) (cs : Word)
    (q : Fin (M.states + 1)) (t : Tape) :
    traceAccept M (false :: cs) q t = traceInstruction M cs t (M.code false q t.read) := by
  cases hi : M.code false q t.read <;> simp [traceAccept, traceInstruction, hi]

theorem traceAccept_true (M : NMachine) (cs : Word)
    (q : Fin (M.states + 1)) (t : Tape) :
    traceAccept M (true :: cs) q t =
      if M.code true q t.read = M.code false q t.read then false
      else traceInstruction M cs t (M.code true q t.read) := by
  cases hi : M.code true q t.read <;> simp [traceAccept, traceInstruction, hi]

theorem countBounded_traceInstruction (M : NMachine) (fuel : Nat)
    (h : ∀ q t, countBounded fuel (fun cs => traceAccept M cs q t) = pathCount M fuel q t)
    (t : Tape) (inst : Instruction (M.states + 1)) :
    countBounded fuel (fun cs => traceInstruction M cs t inst) =
      instructionCount (pathCount M fuel) t inst := by
  cases inst with
  | halt b => cases b <;> simp [traceInstruction, instructionCount]
  | step a d q => exact h q ((t.write a).move d)

/-- Exact numerical trace/path correspondence, for the unchanged registered
machine and its finite tree of distinct instructions. -/
theorem countBounded_traceAccept (M : NMachine) (fuel : Nat)
    (q : Fin (M.states + 1)) (t : Tape) :
    countBounded fuel (fun cs => traceAccept M cs q t) = pathCount M fuel q t := by
  induction fuel generalizing q t with
  | zero => rfl
  | succ fuel ih =>
    rw [countBounded_succ]
    change 0 + countBounded fuel (fun cs => traceAccept M (false :: cs) q t) +
      countBounded fuel (fun cs => traceAccept M (true :: cs) q t) = _
    rw [Nat.zero_add]
    simp only [traceAccept_false, traceAccept_true]
    rw [countBounded_traceInstruction M fuel ih]
    by_cases he : M.code true q t.read = M.code false q t.read
    · simp [he, pathCount]
    · simp only [he, ↓reduceIte]
      rw [countBounded_traceInstruction M fuel ih]
      simp [pathCount, he]

/-- The earlier fixed-length, uniquely zero-padded representation has exactly
the same count as the actual polynomial-time finite-trace verifier. -/
theorem finite_trace_count_eq_fixed_canonical (M : NMachine) (fuel : Nat)
    (q : Fin (M.states + 1)) (t : Tape) :
    countBounded fuel (fun cs => traceAccept M cs q t) =
      countWords fuel (fun cs => canonicalAccept M cs q t) := by
  rw [countBounded_traceAccept, countWords_canonicalAccept]

theorem traceAccept_sound (M : NMachine) (cs : Word)
    (q : Fin (M.states + 1)) (t : Tape) (h : traceAccept M cs q t = true) :
    ∃ out, M.run cs q t = some (true, out) := by
  induction cs generalizing q t with
  | nil => simp [traceAccept] at h
  | cons c cs ih =>
    simp only [traceAccept] at h
    split at h
    · contradiction
    · cases hi : M.code c q t.read with
      | halt b =>
        have hb : b = true := by cases b <;> simp_all
        subst b
        exact ⟨t, by simp [NMachine.run, hi]⟩
      | step a d q' =>
        obtain ⟨out, hout⟩ := ih q' ((t.write a).move d) (by simpa [hi] using h)
        exact ⟨out, by simpa [NMachine.run, hi] using hout⟩

end ConvexUnfolding.MachineCounting
