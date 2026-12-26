module

public import ConvexUnfolding.Machines.Arithmetic.BinaryGCDStep

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

The actual Euclid loop, bounded by the proved natural remainder-iteration
count. Trimming preserves a fixed binary-length bound at every iteration;
two remainders halve the divisor, giving a cubic total instruction clock.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryArithmetic.GCD

open Complexity Complexity.StackProgram Division
open Complexity.StackMachine (set)

def gcdProgram := loop body
def gcdProgramEncoding := bodyEncoding

/-- An actual finite-instruction Euclidean execution. The iteration count
is the proved exact numerical Euclid count, not an assumed runtime field. -/
theorem gcdProgram_runs (B : Nat) (a d : Word) (ha : a.length≤B) (hd : d.length≤B) :
    ∃t out, t≤(EuclidClock.steps (value a) (value d)+1)*stepBudget B ∧
      Exec gcdProgram gcdProgram.start (StackPair.unpacked a d) t (true,out) ∧
      out 0=gcdWords a d := by
  cases hz : wordZero d with
  | false =>
    have hrem := Nat.le_trans (trimmedRemainder_length a d hz) hd
    obtain ⟨s,out,hs,hrest,hout⟩ := gcdProgram_runs B d (trimmedRemainder a d) hd hrem
    obtain ⟨t,ht,hfirst⟩ := body_positive B a d ha hd hz
    have hpos : 0<value d := (wordZero_false d).mp hz
    have hsteps : EuclidClock.steps (value a) (value d)=
        EuclidClock.steps (value d) (value (trimmedRemainder a d))+1 := by
      rw [trimmedRemainder_value,EuclidClock.steps,ite_eq_right (by omega)]
    refine ⟨t+s,out,?_,exec_loop_next body hfirst hrest,?_⟩
    · rw [hsteps]
      simp only [Nat.add_mul,Nat.one_mul] at hs ⊢
      omega
    · rw [gcdWords,ite_eq_right (by simp [hz])]
      exact hout
  | true =>
    obtain ⟨t,ht,he⟩ := body_zero B a d ha hd hz
    have hd0 := (wordZero_correct d).mp hz
    refine ⟨t,set (StackPair.unpacked a d) sourceReg (trim a),?_,exec_loop_exit body he,?_⟩
    · simpa [EuclidClock.steps,hd0] using ht
    · simp [gcdWords,hz]
termination_by value d
decreasing_by exact trimmedRemainder_lt a d hz

def gcdBound (L : Nat) := (2*L+1)*stepBudget L

theorem gcd_unpacked (L : Nat) (a d : Word) (hlen : a.length+d.length≤L) :
    ∃t out, t≤gcdBound L ∧
      Exec gcdProgram gcdProgram.start (StackPair.unpacked a d) t (true,out) ∧
      out 0=gcdWords a d := by
  obtain ⟨t,out,ht,he,ho⟩ := gcdProgram_runs L a d (by omega) (by omega)
  have hsteps := EuclidClock.steps_bound_word (value a) d
  have hcount : EuclidClock.steps (value a) (value d)+1≤2*L+1 := by omega
  exact ⟨t,out,Nat.le_trans ht (Nat.mul_le_mul_right (stepBudget L) hcount),he,ho⟩

end ConvexUnfolding.TargetRuntime.BinaryArithmetic.GCD
