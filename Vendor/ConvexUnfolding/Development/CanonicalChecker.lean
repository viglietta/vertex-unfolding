module

public import ConvexUnfolding.Development.CanonicalGuard
import Lean.Elab.Tactic.Omega

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

The unique-code guard is composed with the unchanged registered certificate
checker. Every guard, restoration, simulation, and single-tape controller step
is covered by an actual counted execution theorem.
-/

@[expose] public section

namespace ConvexUnfolding.MachineCounting

open Complexity Complexity.StackProgram
open Complexity.StackMachine (Registers set)
open Complexity.StackSimulation (compiledController instructionBudget)

def canonicalCheckerProgram (V : Machine) :=
  StackProgram.seq (codeGuard (k := 9) 0 2)
    (StackProgram.seq (StackWords.transfer (k := 9) 2 0) (NTM.checkerProgram V))

def canonicalCheckerEncoding (V : Machine) :=
  (Encoding.fin 8).sum ((Encoding.fin 3).sum (NTM.checkerEncoding V))

def canonicalCheckerStack (V : Machine) : StackMachine.Machine :=
  compile (canonicalCheckerProgram V) (canonicalCheckerEncoding V)

def canonicalCheckTime (g x t : Nat) : Nat := 14 * g + 15 * x + 34 + 5 * t

theorem canonicalChecker_exec (V : Machine) (g x : Word) (r : Registers 9)
    (h0 : r 0 = g) (h1 : r 1 = x) (hj : ∀ j : Fin 10, 2 ≤ j.val → r j = [])
    (T : Nat) (d : Bool) (tape : Tape)
    (hV : runInput V T (pairWords x (NTM.decodeW g)) = some (d, tape)) :
    ∃ time r', time ≤ canonicalCheckTime g.length x.length T ∧
      Exec (canonicalCheckerProgram V) (canonicalCheckerProgram V).start r time
        (canonicalCode g && d, r') := by
  obtain ⟨tg, rg, htg, hgexec, hgout⟩ := codeGuard_exec (k := 9) 0 2 (by decide) g r h0
  cases hgc : canonicalCode g with
  | false =>
    rw [hgc] at hgexec
    refine ⟨tg, rg, ?_, ?_⟩
    · unfold canonicalCheckTime; omega
    · simpa only [canonicalCheckerProgram, codeGuard, StackProgram.seq, hgc, Bool.false_and]
        using exec_seq_failure (codeGuard (k := 9) 0 2)
        (StackProgram.seq (StackWords.transfer (k := 9) 2 0) (NTM.checkerProgram V)) hgexec
  | true =>
    rw [hgc] at hgexec
    have heq := hgout hgc
    rw [heq] at hgexec
    have htr := StackWords.exec_transfer (k := 9) 2 0 (by decide) (guardOutput 0 2 r g)
    have h2 : r 2 = [] := hj 2 (by decide)
    have hrestore : set (set (guardOutput 0 2 r g) 2 []) 0
        (((guardOutput 0 2 r g) 2).reverse ++ (guardOutput 0 2 r g) 0) = r := by
      funext j
      by_cases hj0 : j = 0
      · subst j; simp [guardOutput, h2, h0]
      · by_cases hj2 : j = 2
        · subst j; simp [guardOutput, h2]
        · simp [guardOutput, StackMachine.set, hj0, hj2]
    rw [hrestore] at htr
    obtain ⟨tc, r', htc, hc⟩ := NTM.checker_exec V g x r h0 h1 hj T d tape hV
    have hall := exec_seq _ _ hgexec (exec_seq _ _ htr hc)
    refine ⟨tg + (2 * ((guardOutput 0 2 r g) 2).length + 2 + tc), r', ?_, ?_⟩
    · have hlen : ((guardOutput 0 2 r g) 2).length = g.length := by simp [guardOutput, h2]
      rw [hlen]
      unfold canonicalCheckTime NTM.checkTime at *
      omega
    · simpa only [canonicalCheckerProgram, codeGuard, StackProgram.seq, hgc, Bool.true_and] using hall

theorem canonicalChecker_runs (V : Machine) (g x : Word) (r : Registers 9)
    (h0 : r 0 = g) (h1 : r 1 = x) (hj : ∀ j : Fin 10, 2 ≤ j.val → r j = [])
    (T : Nat) (d : Bool) (tape : Tape)
    (hV : runInput V T (pairWords x (NTM.decodeW g)) = some (d, tape)) :
    ∃ time, ∃ r' : Registers 9, time ≤ canonicalCheckTime g.length x.length T ∧
      StackMachine.run (canonicalCheckerStack V) time ⟨(canonicalCheckerStack V).start, r⟩ =
        some (canonicalCode g && d, r') := by
  obtain ⟨time, r', ht, he⟩ := canonicalChecker_exec V g x r h0 h1 hj T d tape hV
  exact ⟨time, r', ht, compile_exec (canonicalCheckerEncoding V) he⟩

def canonicalCheckerTape (V : Machine) : Machine := compiledController (canonicalCheckerStack V)

def canonicalCheckBound (c k cV kV n : Nat) : Nat :=
  canonicalCheckTime (NTM.clockLength c k n) n
    (powerBound cV kV (2 * n + 1 + NTM.clockLength c k n))

def canonicalCapacity (c k cV kV n : Nat) : Nat :=
  NTM.clockLength c k n + n + canonicalCheckBound c k cV kV n

def canonicalTail (V : Machine) (c k cV kV n : Nat) : Nat :=
  canonicalCheckBound c k cV kV n *
    instructionBudget (canonicalCheckerStack V) (canonicalCapacity c k cV kV n)

theorem canonicalCheckBound_polynomial (c k cV kV : Nat) :
    PolynomialBound (canonicalCheckBound c k cV kV) := by
  have hL := NTM.polynomialBound_clockLength c k
  have hin := ((PolynomialBound.constant 2).mul PolynomialBound.identity).add
    (PolynomialBound.constant 1) |>.add hL
  have hV := (PolynomialBound.power cV kV).comp hin
  exact ((((PolynomialBound.constant 14).mul hL).add
    ((PolynomialBound.constant 15).mul PolynomialBound.identity)).add
      (PolynomialBound.constant 34)).add ((PolynomialBound.constant 5).mul hV)

theorem canonicalTail_polynomial (V : Machine) (c k cV kV : Nat) :
    PolynomialBound (canonicalTail V c k cV kV) := by
  have hL := NTM.polynomialBound_clockLength c k
  have hC := canonicalCheckBound_polynomial c k cV kV
  have hcap : PolynomialBound (canonicalCapacity c k cV kV) :=
    (hL.add PolynomialBound.identity).add hC
  have hib : PolynomialBound
      (fun n => instructionBudget (canonicalCheckerStack V) (canonicalCapacity c k cV kV n)) :=
    (((PolynomialBound.constant 4).mul
      (((PolynomialBound.constant ((canonicalCheckerStack V).stacks + 1)).mul
        (hcap.add (PolynomialBound.constant 1))).add (PolynomialBound.constant 1))).add
          (PolynomialBound.constant 13))
  exact hC.mul hib

theorem canonicalChecker_phase (V : Machine) (c k cV kV : Nat)
    (hV : ∀ u : Word, ∃ time decision tape, time ≤ powerBound cV kV u.length ∧
      runInput V time u = some (decision, tape))
    (x g : Word) (R : Registers 9) (hR : NTM.ClockResult c k x R)
    (hg : g.length = NTM.clockLength c k x.length) (t : Tape)
    (ht : (StackEncoding.homeTape (set R 0 g)).Equivalent t) :
    ∃ time res, time ≤ canonicalTail V c k cV kV x.length ∧
      Complexity.run (canonicalCheckerTape V) time ⟨(canonicalCheckerTape V).start, t⟩ = some res ∧
      (res.1 = true ↔ canonicalCode g = true ∧ Accepts V (pairWords x (NTM.decodeW g))) := by
  let u := pairWords x (NTM.decodeW g)
  obtain ⟨T, d, tape, hT, hVu⟩ := hV u
  have hdec := NTM.decodeW_length g
  have hu : u.length ≤ 2 * x.length + 1 + NTM.clockLength c k x.length := by
    simp only [u, pairWords_length]; omega
  have hTV : T ≤ powerBound cV kV (2 * x.length + 1 + NTM.clockLength c k x.length) :=
    Nat.le_trans hT (powerBound_mono cV kV hu)
  obtain ⟨T₂, r', hT₂, hS2⟩ := canonicalChecker_runs V g x (set R 0 g) (by simp) (by simp [hR.2.1])
    (by
      intro j hj
      have hj0 : j ≠ 0 := fun h => by subst h; simp at hj
      simp [StackMachine.set, hj0, hR.2.2 j hj]) T d tape hVu
  have hT₂' : T₂ ≤ canonicalCheckBound c k cV kV x.length := by
    unfold canonicalCheckBound canonicalCheckTime at *
    rw [hg] at hT₂
    omega
  have hroom : StackSimulation.Room (set R 0 g) T₂ (canonicalCapacity c k cV kV x.length) := by
    intro j
    unfold canonicalCapacity
    by_cases hj0 : j = 0
    · subst j; simp [hg]; omega
    by_cases hj1 : j = 1
    · subst j; simp [hR.2.1]; omega
    have hj : 2 ≤ j.val := by
      have h0 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
      have h1 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
      omega
    simp [StackMachine.set, hj0, hR.2.2 j hj]
    omega
  obtain ⟨time, res, htime, hrun, hpost⟩ := StackSimulation.controller_simulates
    (canonicalCheckerStack V) T₂ ⟨(canonicalCheckerStack V).start, set R 0 g⟩
    (canonicalCode g && d, r') hS2 (canonicalCapacity c k cV kV x.length) hroom t ht
  refine ⟨time, res, Nat.le_trans htime (Nat.mul_le_mul_right _ hT₂'), hrun, ?_⟩
  rw [hpost.1]
  have hd : d = true ↔ Accepts V u := by
    constructor
    · intro he; rw [he] at hVu; exact ⟨T, tape, hVu⟩
    · rintro ⟨T', tape', hacc⟩
      exact (Prod.mk.inj (run_deterministic V (initial V u) hVu hacc)).1
  simp only [Bool.and_eq_true, hd, u]

end ConvexUnfolding.MachineCounting
