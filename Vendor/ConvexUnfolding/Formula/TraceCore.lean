module

public import Complexity.NTM.Verifier
import Lean.Elab.Tactic.Omega

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

A concrete finite-control stack verifier for distinct instruction traces of the
registered nondeterministic machine. A trace ends at its halting instruction;
there are no trailing choice bits, and identical instructions use false only.
The simulation rejects exhausted traces and has a counted linear stack bound
on every input, without assuming that the simulated machine halts.
-/

@[expose] public section

namespace ConvexUnfolding.MachineCounting

open Complexity Complexity.StackProgram
open Complexity.StackMachine (Registers set branch)
open Complexity.TapeToStacks (high low pairSymbol symbols readCost pairSymbol_bits)
open Complexity.NTM (sideRegister)

def traceAccept (M : NMachine) : Word → Fin (M.states + 1) → Tape → Bool
  | [], _, _ => false
  | c :: cs, q, t =>
    if c = true ∧ M.code true q t.read = M.code false q t.read then false
    else match M.code c q t.read with
      | .halt b => b && cs.isEmpty
      | .step a d q' => traceAccept M cs q' ((t.write a).move d)

abbrev TraceLabel (M : NMachine) := Sum (NTM.Label M) Bool

def traceEncoding (M : NMachine) : Encoding (TraceLabel M) :=
  (NTM.labelEncoding M).sum Encoding.bool

def traceCore (M : NMachine) {k : Nat} (ch lt rt : Fin (k + 1)) :
    Program k (TraceLabel M) where
  start := .inl (.read M.start false)
  code label := match label with
    | .inr b => .halt b
    | .inl label => match label with
      | .read q side =>
        .pop (sideRegister lt rt side) (.inl (.choose q .blank))
          (.inl (.readLow q side false)) (.inl (.readLow q side true))
      | .readLow q side first =>
        .pop (sideRegister lt rt side) (.inl (.choose q (pairSymbol first false)))
          (.inl (.choose q (pairSymbol first false))) (.inl (.choose q (pairSymbol first true)))
      | .choose q a => .pop ch (.inr false) (.inl (.exec false q a)) (.inl (.exec true q a))
      | .exec c q a =>
        if c = true ∧ M.code true q a = M.code false q a then .halt false
        else match M.code c q a with
          | .halt false => .halt false
          | .halt true => .pop ch (.inr true) (.inr false) (.inr false)
          | .step a' .stay q' => .goto (.inl (.choose q' a'))
          | .step a' .left q' => .push rt (low a') (.inl (.writeHigh q' true (high a')))
          | .step a' .right q' => .push lt (low a') (.inl (.writeHigh q' false (high a')))
      | .writeHigh q side first =>
        .push (sideRegister lt rt (!side)) first (.inl (.read q side))

theorem traceCore_read (M : NMachine) {k : Nat} (ch lt rt : Fin (k + 1))
    (q : Fin (M.states + 1)) (side : Bool) (xs : List Symbol) (r : Registers k)
    (hr : r (sideRegister lt rt side) = symbols xs) (time : Nat) (result : Bool × Registers k)
    (h : Exec (traceCore M ch lt rt) (.inl (.choose q (xs.headD .blank)))
      (set r (sideRegister lt rt side) (symbols (xs.drop 1))) time result) :
    Exec (traceCore M ch lt rt) (.inl (.read q side)) r (time + readCost xs) result := by
  cases xs with
  | nil =>
    exact .next (by simp [StackProgram.step, traceCore, hr, branch, symbols]) h
  | cons a rest =>
    have hs : StackProgram.step (traceCore M ch lt rt) (.inl (.read q side)) r =
        .inr (.inl (.readLow q side (high a)),
          set r (sideRegister lt rt side) (low a :: symbols rest)) := by
      cases hhigh : high a <;> simp [StackProgram.step, traceCore, symbols, branch, hr, hhigh]
    have ht : StackProgram.step (traceCore M ch lt rt) (.inl (.readLow q side (high a)))
        (set r (sideRegister lt rt side) (low a :: symbols rest)) =
        .inr (.inl (.choose q a), set r (sideRegister lt rt side) (symbols rest)) := by
      have hp := pairSymbol_bits a
      cases hlow : low a <;> simp_all [StackProgram.step, traceCore, branch]
    exact .next hs (.next ht (by simpa [readCost] using h))

/-- All traces, including malformed and nonhalting prefixes, are decided using
at most five stack instructions per choice and two terminal instructions. -/
theorem traceCore_simulates (M : NMachine) {k : Nat} (ch lt rt : Fin (k + 1))
    (hcl : ch ≠ lt) (hcr : ch ≠ rt) (hlr : lt ≠ rt)
    (cs : Word) (q : Fin (M.states + 1)) (t : Tape) (b : Bool)
    (hrun : traceAccept M cs q t = b) (r : Registers k)
    (hch : r ch = cs) (hlt : r lt = symbols t.left) (hrt : r rt = symbols (t.right.drop 1)) :
    ∃ time r', time ≤ 5 * cs.length + 2 ∧
      Exec (traceCore M ch lt rt) (.inl (.choose q t.read)) r time (b, r') := by
  induction cs generalizing q t b r with
  | nil =>
    have hb : b = false := hrun.symm
    rw [hb]
    refine ⟨2, set r ch [], by simp, .next (q' := .inr false) (r' := set r ch []) ?_ (.halt ?_)⟩
    · simp [StackProgram.step, traceCore, hch, branch]
    · simp [StackProgram.step, traceCore]
  | cons c cs ih =>
    let r₁ := set r ch cs
    have hchoose : StackProgram.step (traceCore M ch lt rt) (.inl (.choose q t.read)) r =
        .inr (.inl (.exec c q t.read), r₁) := by
      cases c <;> simp [StackProgram.step, traceCore, hch, r₁, branch]
    have hlt₁ : r₁ lt = symbols t.left := by simp [r₁, Ne.symm hcl, hlt]
    have hrt₁ : r₁ rt = symbols (t.right.drop 1) := by simp [r₁, Ne.symm hcr, hrt]
    have hch₁ : r₁ ch = cs := by simp [r₁]
    by_cases hd : c = true ∧ M.code true q t.read = M.code false q t.read
    · have hb : b = false := by simpa [traceAccept, hd] using hrun.symm
      rw [hb]
      exact ⟨2, r₁, by simp, .next hchoose (.halt (by
        simp [StackProgram.step, traceCore, hd]))⟩
    · cases hc : M.code c q t.read with
      | halt decision =>
        cases decision with
        | false =>
          have hb : b = false := by simpa [traceAccept, hd, hc] using hrun.symm
          rw [hb]
          exact ⟨2, r₁, by simp, .next hchoose (.halt (by
            simp [StackProgram.step, traceCore, hd, hc]))⟩
        | true =>
          have hb : b = cs.isEmpty := by simpa [traceAccept, hd, hc] using hrun.symm
          rw [hb]
          refine ⟨3, set r₁ ch cs.tail, by simp; omega,
            .next hchoose (.next (q' := .inr cs.isEmpty) (r' := set r₁ ch cs.tail) ?_ (.halt ?_))⟩
          · cases cs with
            | nil => simp [StackProgram.step, traceCore, hd, hc, hch₁, branch]
            | cons v vs => cases v <;> simp [StackProgram.step, traceCore, hd, hc, hch₁, branch]
          · simp [StackProgram.step, traceCore]
      | step a d q' =>
        have hnext : traceAccept M cs q' ((t.write a).move d) = b := by
          simpa [traceAccept, hd, hc] using hrun
        cases d with
        | stay =>
          obtain ⟨time, r', ht, he⟩ := ih q' ((t.write a).move .stay) b hnext r₁ hch₁
            (by simpa [Tape.move, Tape.write] using hlt₁)
            (by simpa [Tape.move, Tape.write] using hrt₁)
          have he' : Exec (traceCore M ch lt rt) (.inl (.choose q' a)) r₁ time (b, r') := by
            simpa [Tape.move, Tape.write, Tape.read] using he
          refine ⟨time + 1 + 1, r', by simp only [List.length_cons]; omega,
            .next hchoose (.next ?_ he')⟩
          simp [StackProgram.step, traceCore, hd, hc]
        | right =>
          let r₂ := set r₁ lt (low a :: r₁ lt)
          let r₃ := set r₂ lt (high a :: r₂ lt)
          have hlt₃ : r₃ lt = symbols (a :: t.left) := by simp [r₃, r₂, hlt₁, symbols]
          have hrt₃ : r₃ (sideRegister lt rt false) = symbols (t.right.drop 1) := by
            simp [r₃, r₂, sideRegister, Ne.symm hlr, hrt₁]
          have htape : (t.write a).move .right = ⟨a :: t.left, t.right.drop 1⟩ := by
            rw [Tape.move_right_eq]; simp [Tape.write]
          rw [htape] at hnext
          obtain ⟨time, r', ht, he⟩ := ih q' ⟨a :: t.left, t.right.drop 1⟩ b hnext
            (set r₃ (sideRegister lt rt false) (symbols ((t.right.drop 1).drop 1)))
            (by simp [r₃, r₂, sideRegister, hcl, hcr, hch₁])
            (by simp [sideRegister, hlr, hlt₃]) (by simp [sideRegister])
          have hread := traceCore_read M ch lt rt q' false (t.right.drop 1) r₃ hrt₃ time (b, r')
            (by simpa [Tape.read] using he)
          have hcost := TapeToStacks.readCost_le (t.right.drop 1)
          refine ⟨time + readCost (t.right.drop 1) + 1 + 1 + 1, r',
            by simp only [List.length_cons]; omega,
            .next hchoose (.next (q' := .inl (.writeHigh q' false (high a))) (r' := r₂) ?_
              (.next (q' := .inl (.read q' false)) (r' := r₃) ?_ hread))⟩
          · simp [StackProgram.step, traceCore, hd, hc, r₂]
          · simp [StackProgram.step, traceCore, sideRegister, r₃, r₂]
        | left =>
          let r₂ := set r₁ rt (low a :: r₁ rt)
          let r₃ := set r₂ rt (high a :: r₂ rt)
          have hrt₃ : r₃ rt = symbols (a :: t.right.drop 1) := by simp [r₃, r₂, hrt₁, symbols]
          have hlt₃ : r₃ (sideRegister lt rt true) = symbols t.left := by
            simp [r₃, r₂, sideRegister, hlr, hlt₁]
          have htape : (t.write a).move .left =
              ⟨t.left.drop 1, t.left.headD .blank :: a :: t.right.drop 1⟩ := by
            rw [Tape.move_left_eq]; simp [Tape.write]
          rw [htape] at hnext
          obtain ⟨time, r', ht, he⟩ := ih q'
            ⟨t.left.drop 1, t.left.headD .blank :: a :: t.right.drop 1⟩ b hnext
            (set r₃ (sideRegister lt rt true) (symbols (t.left.drop 1)))
            (by simp [r₃, r₂, sideRegister, hcl, hcr, hch₁])
            (by simp [sideRegister]) (by simp [sideRegister, Ne.symm hlr, hrt₃])
          have hread := traceCore_read M ch lt rt q' true t.left r₃ hlt₃ time (b, r')
            (by simpa [Tape.read] using he)
          have hcost := TapeToStacks.readCost_le t.left
          refine ⟨time + readCost t.left + 1 + 1 + 1, r',
            by simp only [List.length_cons]; omega,
            .next hchoose (.next (q' := .inl (.writeHigh q' true (high a))) (r' := r₂) ?_
              (.next (q' := .inl (.read q' true)) (r' := r₃) ?_ hread))⟩
          · simp [StackProgram.step, traceCore, hd, hc, r₂]
          · simp [StackProgram.step, traceCore, sideRegister, r₃, r₂]

theorem traceCore_runs (M : NMachine) {k : Nat} (ch lt rt : Fin (k + 1))
    (hcl : ch ≠ lt) (hcr : ch ≠ rt) (hlr : lt ≠ rt)
    (cs input : Word) (r : Registers k)
    (hch : r ch = cs) (hlt : r lt = []) (hrt : r rt = symbols (input.map Symbol.bit)) :
    ∃ time r', time ≤ 5 * cs.length + 4 ∧
      Exec (traceCore M ch lt rt) (traceCore M ch lt rt).start r time
        (traceAccept M cs M.start (Tape.ofInput input), r') := by
  obtain ⟨time, r', ht, he⟩ := traceCore_simulates M ch lt rt hcl hcr hlr cs M.start
    (Tape.ofInput input) _ rfl
    (set r (sideRegister lt rt false) (symbols ((input.map Symbol.bit).drop 1)))
    (by simp [sideRegister, hcr, hch])
    (by simp [sideRegister, hlr, hlt, Tape.ofInput, symbols])
    (by simp [sideRegister, Tape.ofInput])
  have hread := traceCore_read M ch lt rt M.start false (input.map Symbol.bit) r
    (by simpa [sideRegister] using hrt) time _ (by simpa [Tape.ofInput, Tape.read] using he)
  have hcost := TapeToStacks.readCost_le (input.map Symbol.bit)
  exact ⟨time + readCost (input.map Symbol.bit), r', by omega, hread⟩

end ConvexUnfolding.MachineCounting
