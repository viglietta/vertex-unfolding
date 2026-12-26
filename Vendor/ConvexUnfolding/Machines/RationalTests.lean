module

public import ConvexUnfolding.Machines.RationalRegisters

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Finite-control canonicality tests: disallow a negative zero numerator and
recognize the literal canonical gcd word `[true]`. These are actual bit
instructions, with at most three steps each.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryRational

open Complexity Complexity.StackProgram BinaryArithmetic
open Complexity.StackMachine (set branch)

def signAllowed (negative : Bool) (n : Word) : Bool := (!negative)||(!n.isEmpty)

theorem signAllowed_correct (negative : Bool) (n : Word) (hc : Canonical n) :
    signAllowed negative n=true ↔ (value n=0 → negative=false) := by
  rw [canonical_zero_iff n hc]
  cases negative <;> cases n <;> simp [signAllowed]

def signTest : Program 13 (Fin 4) where
  start := 0
  code q := if q=0 then .peek signReg 3 2 1
    else if q=1 then .peek numerator 3 2 2
    else if q=2 then .halt true
    else .halt false

theorem signTest_runs (r : Store) (b : Bool) (n : Word)
    (hs : r signReg=[b]) (hn : r numerator=n) :
    ∃t, t≤3 ∧ Exec signTest signTest.start r t (signAllowed b n,r) := by
  cases b
  · refine ⟨2,by omega,?_⟩
    apply Exec.next (q':=2) (r':=r)
    · simp [StackProgram.step,signTest,hs,branch]
    · exact .halt (by simp [StackProgram.step,signTest,signAllowed])
  · cases n with
    | nil =>
      refine ⟨3,by omega,?_⟩
      apply Exec.next (q':=1) (r':=r)
      · simp [StackProgram.step,signTest,hs,branch]
      · apply Exec.next (q':=3) (r':=r)
        · simp [StackProgram.step,signTest,hn,branch]
        · exact .halt (by simp [StackProgram.step,signTest,signAllowed])
    | cons c cs =>
      refine ⟨3,by omega,?_⟩
      apply Exec.next (q':=1) (r':=r)
      · simp [StackProgram.step,signTest,hs,branch]
      · apply Exec.next (q':=2) (r':=r)
        · cases c <;> simp [StackProgram.step,signTest,hn,branch]
        · exact .halt (by simp [StackProgram.step,signTest,signAllowed])

def oneTest : Program 13 (Fin 4) where
  start := 0
  code q := if q=0 then .pop (7:Fin 14) 3 3 1
    else if q=1 then .peek (7:Fin 14) 2 3 3
    else if q=2 then .halt true
    else .halt false

theorem oneTest_runs (r : Store) :
    ∃t, t≤3 ∧ Exec oneTest oneTest.start r t
      (decide (r 7=[true]),set r (7:Fin 14) (r 7).tail) := by
  change ∃t, t≤3 ∧ Exec oneTest 0 r t (decide (r 7=[true]),set r (7:Fin 14) (r 7).tail)
  cases hw : r 7 with
  | nil =>
    refine ⟨2,by omega,?_⟩
    have he : Exec oneTest 0 r 2 (false,set r (7:Fin 14) []) := by
      apply Exec.next (q':=3) (r':=set r (7:Fin 14) [])
      · simp [StackProgram.step,oneTest,hw,branch]
      · exact .halt (by simp [StackProgram.step,oneTest])
    simpa [hw] using he
  | cons b bs =>
    cases b
    · refine ⟨2,by omega,?_⟩
      have he : Exec oneTest 0 r 2 (false,set r (7:Fin 14) bs) := by
        apply Exec.next (q':=3) (r':=set r (7:Fin 14) bs)
        · simp [StackProgram.step,oneTest,hw,branch]
        · exact .halt (by simp [StackProgram.step,oneTest])
      simpa [hw] using he
    · cases bs with
      | nil =>
        refine ⟨3,by omega,?_⟩
        have he : Exec oneTest 0 r 3 (true,set r (7:Fin 14) []) := by
          apply Exec.next (q':=1) (r':=set r (7:Fin 14) [])
          · simp [StackProgram.step,oneTest,hw,branch]
          · apply Exec.next (q':=2) (r':=set r (7:Fin 14) [])
            · simp [StackProgram.step,oneTest,branch]
            · exact .halt (by simp [StackProgram.step,oneTest])
        simpa [hw] using he
      | cons c cs =>
        refine ⟨3,by omega,?_⟩
        have he : Exec oneTest 0 r 3 (false,set r (7:Fin 14) (c::cs)) := by
          apply Exec.next (q':=1) (r':=set r (7:Fin 14) (c::cs))
          · simp [StackProgram.step,oneTest,hw,branch]
          · apply Exec.next (q':=3) (r':=set r (7:Fin 14) (c::cs))
            · cases c <;> simp [StackProgram.step,oneTest,branch]
            · exact .halt (by simp [StackProgram.step,oneTest])
        simpa [hw] using he

end ConvexUnfolding.TargetRuntime.BinaryRational
