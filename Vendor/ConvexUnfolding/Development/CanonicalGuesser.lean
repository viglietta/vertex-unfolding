module

public import ConvexUnfolding.Machines.CountedGuess
import Lean.Elab.Tactic.Omega

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

A concrete nondeterministic clock/guess/check machine with uniquely coded
bounded witnesses. Phase proofs instantiate the unchanged registered clock,
guesser, tape equivalence, and compiler semantics. The only new checker
operation is the proved canonical-code guard.
-/

@[expose] public section

namespace ConvexUnfolding.MachineCounting

open Complexity Complexity.NTM
open Complexity.StackMachine (Registers set)
open Complexity.StackSimulation (compiledController instructionBudget)

def canonicalGuesser (V : Machine) (c k : Nat) : NMachine :=
  seq (lift (clockTape c k)) (seq guessMachine (lift (canonicalCheckerTape V)))

def canonicalGuesserBound (V : Machine) (c k cV kV n : Nat) : Nat :=
  StackCompile.budget (clockMachine c k) n (clockTime c k n) +
    (2 * clockLength c k n + 2) + canonicalTail V c k cV kV n

theorem canonicalGuesserBound_polynomial (V : Machine) (c k cV kV : Nat) :
    PolynomialBound (canonicalGuesserBound V c k cV kV) :=
  ((StackCompile.polynomialBound_budget (clockMachine c k) (clockTime c k)
    (polynomialBound_clockTime c k)).add
      (((PolynomialBound.constant 2).mul (polynomialBound_clockLength c k)).add
        (PolynomialBound.constant 2))).add (canonicalTail_polynomial V c k cV kV)

theorem canonicalGuesser_phases (V : Machine) (c k : Nat) (x : Word) :
    ∃ off : Nat,
      off ≤ StackCompile.budget (clockMachine c k) x.length (clockTime c k x.length) ∧
      ∃ R : Registers 9, ClockResult c k x R ∧
      ∀ cs : List Bool, cs.length = off + (2 * clockLength c k x.length + 2) →
        ∃ q' t', Steps (canonicalGuesser V c k) (canonicalGuesser V c k).start (Tape.ofInput x) cs q' t' ∧
          (q' = seqRight (lift (clockTape c k)) (seq guessMachine (lift (canonicalCheckerTape V)))
            (seqRight guessMachine (lift (canonicalCheckerTape V)) (lift (canonicalCheckerTape V)).start) ∧
          (StackEncoding.homeTape
            (set R 0 ((cs.drop off).take (clockLength c k x.length)))).Equivalent t') := by
  obtain ⟨T₁, R₁, hT₁, hrun₁, hR₁⟩ := clock_runs c k x
  obtain ⟨time₁, t₁, htime₁, hD1, heq₁⟩ :=
    compile_simulate_tape (clockMachine c k) T₁ x (true, R₁) hrun₁
  obtain ⟨n₁, q₁, hn₁, hsteps₁, hhalt₁⟩ :=
    halt_steps (clockTape c k) time₁ (clockTape c k).start (Tape.ofInput x) true t₁ hD1
  have hbudget := StackCompile.budget_mono (clockMachine c k) x.length hT₁
  refine ⟨n₁ + 1, by omega, R₁, hR₁, ?_⟩
  intro cs hcs
  -- split the choices
  obtain ⟨c₁, B, hB⟩ : ∃ c₁ B, cs.drop n₁ = c₁ :: B := by
    cases h : cs.drop n₁ with
    | nil => have := congrArg List.length h; simp at this; omega
    | cons c₁ B => exact ⟨c₁, B, rfl⟩
  have hBlen : B.length = 2 * clockLength c k x.length + 2 := by
    have := congrArg List.length hB; simp at this; omega
  obtain ⟨c₂, hB2⟩ : ∃ c₂, B.drop (2 * clockLength c k x.length + 1) = [c₂] := by
    cases h : B.drop (2 * clockLength c k x.length + 1) with
    | nil => have := congrArg List.length h; simp at this; omega
    | cons c₂ rest =>
      have := congrArg List.length h
      simp at this
      have hr : rest = [] := List.length_eq_zero_iff.mp (by omega)
      exact ⟨c₂, by rw [hr]⟩
  have hcsplit :
      cs = cs.take n₁ ++ ([c₁] ++ (B.take (2 * clockLength c k x.length + 1) ++ [c₂])) := by
    rw [← hB2, List.take_append_drop, List.singleton_append, ← hB, List.take_append_drop]
  have hdrop : cs.drop (n₁ + 1) = B := by
    rw [← List.drop_drop, hB]; rfl
  -- phase 1: the clock
  have hlenA : (cs.take n₁).length = n₁ := by
    have := congrArg List.length hB
    simp at this
    simp
    omega
  have hA := (hsteps₁ (cs.take n₁) hlenA).seqLeft (B := seq guessMachine (lift (canonicalCheckerTape V)))
  have hcont₁ := steps_continue (lift (clockTape c k)) (seq guessMachine (lift (canonicalCheckerTape V)))
    c₁ q₁ t₁ hhalt₁
  -- phase 2: guessing on the canonical tape, transferred to the actual tape
  obtain ⟨rest, hhome, hhomeSet⟩ := homeTape_register_zero R₁
  have hR0 : R₁ 0 = List.replicate (clockLength c k x.length) true := hR₁.1
  let canonical : Tape :=
    ⟨[.sep, .blank],
      (List.replicate (clockLength c k x.length) true).map Symbol.bit ++ .sep :: rest⟩
  have hcanon : canonical.Equivalent (t₁.write t₁.read) := by
    have h1 : ((StackEncoding.homeTape R₁).move .right) = canonical := by
      rw [hhome, hR0]; rfl
    rw [← h1]
    exact heq₁.trans (write_read_equivalent t₁).symm
  have hG := guess_phase (List.replicate (clockLength c k x.length) true) [.blank] rest
    (B.take (2 * clockLength c k x.length + 1)) (by simp; omega)
  simp only [List.length_replicate] at hG
  obtain ⟨u', hGu, hequ⟩ := hG.equivalent (t₁.write t₁.read) hcanon
  have hu'read : u'.read = .sep := by rw [← hequ.read]; rfl
  have hcont₂ := steps_continue guessMachine (lift (canonicalCheckerTape V)) c₂ 1 u'
    (guess_halt c₂ u' hu'read)
  have hBsteps := (hGu.seqLeft (B := lift (canonicalCheckerTape V))).trans hcont₂
  have hall := hA.trans (hcont₁.trans (hBsteps.seqRight (A := lift (clockTape c k))))
  refine ⟨_, u'.write u'.read, ?_, rfl, ?_⟩
  · rw [hcsplit]
    exact hall
  · rw [hdrop, hhomeSet]
    have htake : (B.take (2 * clockLength c k x.length + 1)).take (clockLength c k x.length) =
        B.take (clockLength c k x.length) := by
      rw [List.take_take]; congr 1; omega
    rw [← htake]
    exact hequ.trans (write_read_equivalent u').symm

theorem canonicalGuesser_run_checker (V : Machine) (c k : Nat) (cs : List Bool) (t : Tape) :
    (canonicalGuesser V c k).run cs
      (seqRight (lift (clockTape c k)) (seq guessMachine (lift (canonicalCheckerTape V)))
        (seqRight guessMachine (lift (canonicalCheckerTape V)) (lift (canonicalCheckerTape V)).start)) t =
      Complexity.run (canonicalCheckerTape V) cs.length ⟨(canonicalCheckerTape V).start, t⟩ :=
  (run_seqRight _ _ _ _ _).trans ((run_seqRight _ _ _ _ _).trans (lift_run _ _ _ _))

theorem canonicalGuesser_spec (V : Machine) (c k cV kV : Nat)
    (hV : ∀ u : Word, ∃ time decision tape, time ≤ powerBound cV kV u.length ∧
      runInput V time u = some (decision, tape))
    (x : Word) :
    (∀ cs : List Bool, canonicalGuesserBound V c k cV kV x.length ≤ cs.length →
      (canonicalGuesser V c k).run cs (canonicalGuesser V c k).start (Tape.ofInput x) ≠ none) ∧
    ((∃ cs tape, (canonicalGuesser V c k).run cs (canonicalGuesser V c k).start (Tape.ofInput x) =
        some (true, tape)) ↔
      ∃ w : Word, w.length ≤ powerBound c k x.length ∧ Accepts V (pairWords x w)) := by
  obtain ⟨off, hoff, R, hR, hphase⟩ := canonicalGuesser_phases V c k x
  let pre := off + (2 * clockLength c k x.length + 2)
  have hshort : ∀ cs : List Bool, cs.length ≤ pre →
      (canonicalGuesser V c k).run cs (canonicalGuesser V c k).start (Tape.ofInput x) = none := by
    intro cs hcs
    apply run_phase_short (n := pre) _ cs hcs
    intro cs' hcs'
    obtain ⟨q', t', hs, _⟩ := hphase cs' hcs'
    exact ⟨q', t', hs⟩
  -- every long run is a run of the checker phase
  have hlong : ∀ cs : List Bool, pre ≤ cs.length →
      ∃ time res, time ≤ canonicalTail V c k cV kV x.length ∧
        (res.1 = true ↔
          canonicalCode ((cs.drop off).take (clockLength c k x.length)) = true ∧
          Accepts V (pairWords x (decodeW ((cs.drop off).take (clockLength c k x.length))))) ∧
        ∃ t', Complexity.run (canonicalCheckerTape V) time ⟨(canonicalCheckerTape V).start, t'⟩ = some res ∧
          (canonicalGuesser V c k).run cs (canonicalGuesser V c k).start (Tape.ofInput x) =
            Complexity.run (canonicalCheckerTape V) (cs.length - pre) ⟨(canonicalCheckerTape V).start, t'⟩ := by
    intro cs hcs
    obtain ⟨q', t', ⟨hq', heq⟩, hrun⟩ := run_phase_long (n := pre)
      (P := fun (cs : List Bool) (q' : Fin ((canonicalGuesser V c k).states + 1)) (t' : Tape) =>
        q' = seqRight (lift (clockTape c k))
          (seq guessMachine (lift (canonicalCheckerTape V)))
            (seqRight guessMachine (lift (canonicalCheckerTape V)) (lift (canonicalCheckerTape V)).start) ∧
          (StackEncoding.homeTape
            (set R 0 ((cs.drop off).take (clockLength c k x.length)))).Equivalent t')
      (fun cs' hcs' => by
        obtain ⟨q', t', hs, hq, he⟩ := hphase cs' hcs'
        exact ⟨q', t', hs, hq, he⟩) cs hcs
    have hgtake : ((cs.take pre).drop off).take (clockLength c k x.length) =
        (cs.drop off).take (clockLength c k x.length) := by
      rw [List.drop_take, List.take_take]; congr 1; omega
    rw [hgtake] at heq
    have hglen : ((cs.drop off).take (clockLength c k x.length)).length =
        clockLength c k x.length := by simp; omega
    obtain ⟨time, res, htime, hres, hacc⟩ :=
      canonicalChecker_phase V c k cV kV hV x ((cs.drop off).take (clockLength c k x.length)) R hR hglen
        t' heq
    refine ⟨time, res, htime, hacc, t', hres, ?_⟩
    rw [hrun, hq', canonicalGuesser_run_checker, List.length_drop]
  have hbound :
      pre + canonicalTail V c k cV kV x.length ≤ canonicalGuesserBound V c k cV kV x.length := by
    unfold canonicalGuesserBound
    omega
  have hm : clockLength c k x.length = 2 * powerBound c k x.length := by
    simp only [clockLength, powerBound_eq, Nat.mul_assoc]
  refine ⟨?_, ?_⟩
  · intro cs hcs
    obtain ⟨time, res, htime, _, t', hres, hrun⟩ := hlong cs (by omega)
    rw [hrun, run_mono (canonicalCheckerTape V) (by omega) _ res hres]
    simp
  · constructor
    · rintro ⟨cs, tape, hrun⟩
      by_cases hcs : pre ≤ cs.length
      · obtain ⟨time, res, htime, hacc, t', hres, hrun'⟩ := hlong cs hcs
        rw [hrun'] at hrun
        have hdet := run_deterministic (canonicalCheckerTape V) _ hres hrun
        have hres1 : res.1 = true := by rw [hdet]
        refine ⟨decodeW ((cs.drop off).take (clockLength c k x.length)), ?_, (hacc.mp hres1).2⟩
        have := decodeW_length ((cs.drop off).take (clockLength c k x.length))
        have hlen : ((cs.drop off).take (clockLength c k x.length)).length ≤
            clockLength c k x.length := List.length_take_le _ _
        omega
      · rw [hshort cs (by omega)] at hrun
        cases hrun
    · rintro ⟨w, hw, hacc⟩
      let g := paddedCode (powerBound c k x.length) w
      have hglen : g.length = 2 * powerBound c k x.length := paddedCode_length _ w hw
      have hgw : decodeW g = w := paddedCode_decode _ w
      have hgc : canonicalCode g = true := paddedCode_canonical _ w
      let cs := List.replicate off false ++
        (g ++ List.replicate (clockLength c k x.length + 2 + canonicalTail V c k cV kV x.length)
          false)
      have hcslen : cs.length = pre + canonicalTail V c k cV kV x.length := by
        simp [cs, pre, hglen, hm]; omega
      obtain ⟨time, res, htime, hacc', t', hres, hrun⟩ := hlong cs (by omega)
      have hg : (cs.drop off).take (clockLength c k x.length) = g := by
        simp [cs, hm, ← hglen]
      rw [hg, hgw] at hacc'
      refine ⟨cs, res.2, ?_⟩
      rw [hrun, run_mono (canonicalCheckerTape V) (by omega) _ res hres]
      have h1 : res.1 = true := hacc'.mpr ⟨hgc, hacc⟩
      rw [← h1]


end ConvexUnfolding.MachineCounting
