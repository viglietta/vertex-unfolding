module

public import ConvexUnfolding.Machines.FixedWitness
public import Complexity.Nondeterministic
import Lean.Elab.Tactic.Omega

/-!
# Canonical finite paths of the actual registered nondeterministic machine

Copyright (c) 2026 Robert D. Barish. Apache-2.0.

The registered interpreter consumes choices even on deterministic instructions
and ignores suffixes after halting. `canonicalAccept` forces these irrelevant
bits to false. Its exact fixed-length count equals the finite tree of distinct
instruction paths, proved below. No polynomial-time or #P theorem is asserted.
-/

@[expose] public section

namespace ConvexUnfolding.CountingBridge

open Complexity

/-- Number of accepting continuations after executing one actual instruction.
A halt contributes one accepting leaf or zero rejecting leaves. -/
def instructionCount {states : Nat} (next : Fin states → Tape → Nat) (t : Tape) :
    Instruction states → Nat
  | .halt b => if b then 1 else 0
  | .step a d q => next q ((t.write a).move d)

/-- Finite tree of paths in the registered machine. Equal instructions yield
one branch; distinct instructions yield two; a halt is one leaf. -/
def pathCount (M : NMachine) : Nat → Fin (M.states + 1) → Tape → Nat
  | 0, _, _ => 0
  | fuel + 1, q, t =>
      instructionCount (pathCount M fuel) t (M.code false q t.read) +
        if M.code true q t.read = M.code false q t.read then 0
        else instructionCount (pathCount M fuel) t (M.code true q t.read)

/-- A fixed-length canonical encoding of a halting accepting path. It chooses
false at equal instructions and uses only zeros after the halting instruction. -/
def canonicalAccept (M : NMachine) : Word → Fin (M.states + 1) → Tape → Bool
  | [], _, _ => false
  | c :: cs, q, t =>
      if c = true ∧ M.code true q t.read = M.code false q t.read then false
      else match M.code c q t.read with
        | .halt b => b && cs.all (fun x => !x)
        | .step a d q' => canonicalAccept M cs q' ((t.write a).move d)

/-- Execute a single selected instruction with canonical choices thereafter. -/
def canonicalInstruction (M : NMachine) (cs : Word) (t : Tape) :
    Instruction (M.states + 1) → Bool
  | .halt b => b && cs.all (fun x => !x)
  | .step a d q => canonicalAccept M cs q ((t.write a).move d)

/-- The false alternative always supplies the representative of its instruction. -/
theorem canonicalAccept_false (M : NMachine) (cs : Word)
    (q : Fin (M.states + 1)) (t : Tape) :
    canonicalAccept M (false :: cs) q t =
      canonicalInstruction M cs t (M.code false q t.read) := by
  simp [canonicalAccept, canonicalInstruction]

/-- A true alternative is omitted precisely when its instruction duplicates
false's instruction. -/
theorem canonicalAccept_true (M : NMachine) (cs : Word)
    (q : Fin (M.states + 1)) (t : Tape) :
    canonicalAccept M (true :: cs) q t =
      if M.code true q t.read = M.code false q t.read then false
      else canonicalInstruction M cs t (M.code true q t.read) := by
  simp [canonicalAccept, canonicalInstruction]

/-- Exactly one all-zero word of a prescribed length. -/
theorem countWords_all_zero (n : Nat) :
    countWords n (fun cs => cs.all (fun x => !x)) = 1 := by
  unfold countWords
  have heq : sumWords n (fun cs => if cs.all (fun x => !x) then 1 else 0) =
      sumWords n (fun cs => if cs = List.replicate n false then 1 else 0) := by
    apply sumWords_congr
    intro cs hc
    have hz := all_not_iff_replicate cs
    rw [hc] at hz
    cases h : cs.all (fun x => !x) <;> simp_all
  rw [heq]
  simpa using sumWords_singleton (List.replicate n false) 1

/-- Count after a specific instruction, given the induction hypothesis on
shorter paths. -/
theorem countWords_canonicalInstruction (M : NMachine) (fuel : Nat)
    (h : ∀ q t, countWords fuel (fun cs => canonicalAccept M cs q t) = pathCount M fuel q t)
    (t : Tape) (inst : Instruction (M.states + 1)) :
    countWords fuel (fun cs => canonicalInstruction M cs t inst) =
      instructionCount (pathCount M fuel) t inst := by
  cases inst with
  | halt b =>
      cases b with
      | false => simp [canonicalInstruction, instructionCount]
      | true => simpa [canonicalInstruction, instructionCount] using countWords_all_zero fuel
  | step a d q => exact h q ((t.write a).move d)

/-- Exact bridge from canonical fixed-length choice words to distinct actual
instruction paths. The theorem includes deterministic steps and early halts. -/
theorem countWords_canonicalAccept (M : NMachine) (fuel : Nat)
    (q : Fin (M.states + 1)) (t : Tape) :
    countWords fuel (fun cs => canonicalAccept M cs q t) = pathCount M fuel q t := by
  induction fuel generalizing q t with
  | zero => rfl
  | succ fuel ih =>
      change countWords fuel (fun cs => canonicalAccept M (false :: cs) q t) +
        countWords fuel (fun cs => canonicalAccept M (true :: cs) q t) = _
      simp only [canonicalAccept_false, canonicalAccept_true]
      rw [countWords_canonicalInstruction M fuel ih]
      by_cases he : M.code true q t.read = M.code false q t.read
      · simp [he, pathCount]
      · simp only [he, ↓reduceIte]
        rw [countWords_canonicalInstruction M fuel ih]
        simp [pathCount, he]

/-- Canonical acceptance always gives an accepting run of the unchanged
registered interpreter, on the same complete choice word and actual tape. -/
theorem canonicalAccept_sound (M : NMachine) (cs : Word)
    (q : Fin (M.states + 1)) (t : Tape)
    (h : canonicalAccept M cs q t = true) :
    ∃ out, M.run cs q t = some (true, out) := by
  induction cs generalizing q t with
  | nil => simp [canonicalAccept] at h
  | cons c cs ih =>
      simp only [canonicalAccept] at h
      split at h
      · contradiction
      · cases hi : M.code c q t.read with
        | halt b =>
            have hb : b = true := by cases b <;> simp_all [hi]
            subst b
            exact ⟨t, by simp [NMachine.run, hi]⟩
        | step a d q' =>
            obtain ⟨out, hout⟩ := ih q' ((t.write a).move d) (by simpa [hi] using h)
            exact ⟨out, by simpa [NMachine.run, hi] using hout⟩

/-- Replace irrelevant choices by false without changing length. -/
def normalizeChoices (M : NMachine) : Word → Fin (M.states + 1) → Tape → Word
  | [], _, _ => []
  | c :: cs, q, t =>
      let bit := if M.code true q t.read = M.code false q t.read then false else c
      bit :: match M.code c q t.read with
        | .halt _ => List.replicate cs.length false
        | .step a d q' => normalizeChoices M cs q' ((t.write a).move d)

@[simp] theorem normalizeChoices_length (M : NMachine) (cs : Word)
    (q : Fin (M.states + 1)) (t : Tape) :
    (normalizeChoices M cs q t).length = cs.length := by
  induction cs generalizing q t with
  | nil => rfl
  | cons c cs ih =>
      simp only [normalizeChoices, List.length_cons]
      cases hi : M.code c q t.read <;> simp [ih]

/-- Any actual accepting run has a canonical representative of exactly the
same available choice length. This does not count raw representations. -/
theorem normalizeChoices_complete (M : NMachine) (cs : Word)
    (q : Fin (M.states + 1)) (t out : Tape)
    (h : M.run cs q t = some (true, out)) :
    canonicalAccept M (normalizeChoices M cs q t) q t = true := by
  induction cs generalizing q t out with
  | nil => simp [NMachine.run] at h
  | cons c cs ih =>
      have hbit : M.code (if M.code true q t.read = M.code false q t.read then false else c)
          q t.read = M.code c q t.read := by
        split
        · rename_i he
          cases c <;> simp_all
        · rfl
      have hallowed : ¬ ((if M.code true q t.read = M.code false q t.read then false else c) = true ∧
          M.code true q t.read = M.code false q t.read) := by
        by_cases he : M.code true q t.read = M.code false q t.read <;> simp [he]
      cases hi : M.code c q t.read with
      | halt b =>
          have hb : b = true := by simpa [NMachine.run, hi] using congrArg (Option.map Prod.fst) h
          subst b
          simp only [normalizeChoices, hi, canonicalAccept, hallowed, ↓reduceIte, hbit]
          simp
      | step a d q' =>
          have ht : M.run cs q' ((t.write a).move d) = some (true, out) := by
            simpa [NMachine.run, hi] using h
          have hc := ih q' ((t.write a).move d) out ht
          simpa only [normalizeChoices, hi, canonicalAccept, hallowed, ↓reduceIte, hbit] using hc

/-- The support of the finite path count agrees with the registered raw-run
semantics at exactly this available choice length. -/
theorem pathCount_pos_iff (M : NMachine) (fuel : Nat)
    (q : Fin (M.states + 1)) (t : Tape) :
    0 < pathCount M fuel q t ↔
      ∃ cs : Word, cs.length = fuel ∧ ∃ out, M.run cs q t = some (true, out) := by
  rw [← countWords_canonicalAccept, countWords_pos_iff]
  constructor
  · rintro ⟨cs, hcs, hc⟩
    exact ⟨cs, hcs, canonicalAccept_sound M cs q t hc⟩
  · rintro ⟨cs, hcs, out, hc⟩
    exact ⟨normalizeChoices M cs q t, by simp [hcs],
      normalizeChoices_complete M cs q t out hc⟩

/-- This actual registered machine accepts at its first instruction and has
no nondeterministic alternative. -/
def immediateAccept : NMachine where
  states := 0
  start := ⟨0, by decide⟩
  code := fun _ _ _ => .halt true

/-- Every nonempty raw choice word represents that same immediate halt. -/
theorem immediateAccept_raw (c : Bool) (cs : Word) (t : Tape) :
    immediateAccept.run (c :: cs) immediateAccept.start t = some (true, t) := rfl

/-- The ambiguity is already present with one bit and identical instructions. -/
theorem immediateAccept_two_raw_choices (t : Tape) :
    ([false] : Word) ≠ [true] ∧
    immediateAccept.run [false] immediateAccept.start t = some (true, t) ∧
    immediateAccept.run [true] immediateAccept.start t = some (true, t) := by
  exact ⟨by decide, rfl, rfl⟩

/-- Suffixes of every length give more distinct raw representations. -/
theorem immediateAccept_arbitrary_suffix (n : Nat) (t : Tape) :
    immediateAccept.run (false :: List.replicate n true) immediateAccept.start t =
      some (true, t) := rfl

/-- Canonical normalization counts the unique immediate path exactly once. -/
theorem immediateAccept_canonical_count (n : Nat) (t : Tape) :
    countWords (n + 1) (fun cs => canonicalAccept immediateAccept cs immediateAccept.start t) = 1 := by
  rw [countWords_canonicalAccept]
  simp [pathCount, immediateAccept, instructionCount]

end ConvexUnfolding.CountingBridge
