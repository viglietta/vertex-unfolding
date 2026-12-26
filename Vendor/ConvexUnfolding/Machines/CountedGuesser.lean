module

public import ConvexUnfolding.Development.CanonicalGuesser
import Lean.Elab.Tactic.Omega

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Exact numerical multiplicity of the concrete clock/guess/check machine. The
time horizon is the proved actual instruction bound. No raw choice-list count
is substituted for accepting paths, and no decoder multiplicity is ignored.
-/

@[expose] public section

namespace ConvexUnfolding.MachineCounting

open Complexity Complexity.NTM
open Complexity.StackMachine (Registers set)
open ConvexUnfolding.CountingBridge

theorem canonicalGuesser_count (V : Machine) (c k cV kV : Nat)
    (hV : ∀ u : Word, ∃ time decision tape, time ≤ powerBound cV kV u.length ∧
      runInput V time u = some (decision, tape))
    (check : Word → Word → Bool)
    (hcheck : ∀ x w, Accepts V (pairWords x w) ↔ check x w = true)
    (x : Word) (horizon : Nat) (hhorizon : canonicalGuesserBound V c k cV kV x.length ≤ horizon) :
    pathCount (canonicalGuesser V c k) horizon (canonicalGuesser V c k).start (Tape.ofInput x) =
      countBounded (powerBound c k x.length) (check x) := by
  obtain ⟨T₁, R₁, hT₁, hrun₁, hR₁⟩ := clock_runs c k x
  obtain ⟨time₁, t₁, htime₁, hD1, heq₁⟩ :=
    compile_simulate_tape (clockMachine c k) T₁ x (true, R₁) hrun₁
  let B := seq guessMachine (lift (canonicalCheckerTape V))
  obtain ⟨off, hoff, hphase⟩ := pathCount_after_lift (clockTape c k) B time₁
    (clockTape c k).start (Tape.ofInput x) t₁ hD1
  have hbudget := StackCompile.budget_mono (clockMachine c k) x.length hT₁
  have hoff' : off ≤ StackCompile.budget (clockMachine c k) x.length (clockTime c k x.length) := by omega
  let L := clockLength c k x.length
  let remaining := horizon - (off + (2 * L + 2))
  have hrem : canonicalTail V c k cV kV x.length ≤ remaining := by
    unfold remaining L
    unfold canonicalGuesserBound at hhorizon
    omega
  have hlen : off + (2 * L + 2 + remaining) = horizon := by
    unfold remaining L
    unfold canonicalGuesserBound at hhorizon
    omega
  have hclock := hphase (2 * L + 2 + remaining)
  rw [hlen] at hclock
  obtain ⟨rest, hhome, hhomeSet⟩ := homeTape_register_zero R₁
  have hR0 : R₁ 0 = List.replicate L true := hR₁.1
  let canonical : Tape :=
    ⟨[.sep, .blank], (List.replicate L true).map Symbol.bit ++ .sep :: rest⟩
  have hcanon : canonical.Equivalent (t₁.write t₁.read) := by
    have h1 : ((StackEncoding.homeTape R₁).move .right) = canonical := by
      rw [hhome, hR0]
      rfl
    rw [← h1]
    exact heq₁.trans (write_read_equivalent t₁).symm
  have hguess := guess_block_count (lift (canonicalCheckerTape V))
    (List.replicate L true) [.blank] rest remaining
  simp only [List.length_replicate] at hguess
  have hm : L = 2 * powerBound c k x.length := by
    simp only [L, clockLength, powerBound_eq, Nat.mul_assoc]
  calc
    pathCount (canonicalGuesser V c k) horizon (canonicalGuesser V c k).start (Tape.ofInput x)
        = pathCount B (2 * L + 2 + remaining) B.start (t₁.write t₁.read) := hclock
    _ = pathCount B (2 * L + 2 + remaining) B.start canonical :=
      (pathCount_equivalent B _ B.start canonical _ hcanon).symm
    _ = sumWords L (fun g => pathCount (lift (canonicalCheckerTape V)) remaining
        (canonicalCheckerTape V).start ⟨[.blank], .sep :: (g.map Symbol.bit ++ .sep :: rest)⟩) := hguess
    _ = countWords L (fun g => canonicalCode g && check x (decodeW g)) := by
      apply sumWords_congr
      intro g hg
      obtain ⟨time, res, ht, hr, hs⟩ := canonicalChecker_phase V c k cV kV hV x g R₁ hR₁ hg
        (StackEncoding.homeTape (set R₁ 0 g)) (Tape.Equivalent.refl _)
      have hcount := pathCount_lift_halted (canonicalCheckerTape V) time remaining
        (Nat.le_trans ht hrem) (canonicalCheckerTape V).start
        (StackEncoding.homeTape (set R₁ 0 g)) res.1 res.2 hr
      have hbool : res.1 = (canonicalCode g && check x (decodeW g)) := by
        apply Bool.eq_iff_iff.mpr
        simpa only [Bool.and_eq_true, hcheck] using hs
      rw [← hhomeSet g, hcount, hbool]
    _ = countBounded (powerBound c k x.length) (check x) := by
      rw [hm, countWords_canonicalCode]

end ConvexUnfolding.MachineCounting
