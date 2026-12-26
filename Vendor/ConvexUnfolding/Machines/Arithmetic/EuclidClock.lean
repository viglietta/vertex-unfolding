module

public import ConvexUnfolding.Machines.Arithmetic.BinaryWords
public import Init.Data.Nat.Gcd

/-! Copyright (c) 2026 Robert D. Barish.
Apache-2.0. A proved binary-length clock for the actual Euclidean remainder
recursion. This supplies a loop bound for the registered binary gcd program;
it is not itself a registered-machine runtime theorem. -/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.EuclidClock
open Complexity Lean.Grind BinaryArithmetic

theorem word_value_lt_power (w : Word) : value w<2^w.length := by
  induction w with
  | nil => decide
  | cons b bs ih =>
    have hb : bit b≤1 := by cases b <;> decide
    simp only [value,List.length_cons,Nat.pow_succ]
    omega

/-- The second nonzero remainder is less than half the previous divisor. -/
theorem remainder_halves (b r : Nat) (hr : 0<r) (hrb : r<b) : 2*(b%r)<b := by
  by_cases hsmall : 2*r≤b
  · have hmod := Nat.mod_lt b hr
    omega
  · have hmod : b%r=b-r := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    omega

theorem two_remainders_halve (a b : Nat) (hb : 0<b) (hr : 0<a%b) :
    2*(b%(a%b))<b := remainder_halves b (a%b) hr (Nat.mod_lt a hb)

def steps (a b : Nat) : Nat :=
  if b=0 then 0 else steps b (a%b)+1
termination_by b
decreasing_by exact Nat.mod_lt _ (by omega)

/-- This is an actual remainder-iteration count. In particular, a huge first
operand cannot cause a number of Euclidean iterations proportional to its value. -/
theorem steps_bound_power (a b L : Nat) (hb : b<2^L) : steps a b≤2*L := by
  induction L generalizing a b with
  | zero =>
    have hz : b=0 := by simpa using hb
    simp [hz,steps]
  | succ L ih =>
    by_cases hz : b=0
    · simp [hz,steps]
    · by_cases hr : a%b=0
      · rw [steps,if_neg hz,steps,if_pos hr]
        omega
      · have hh := two_remainders_halve a b (by omega) (by omega)
        have hbound : b%(a%b)<2^L := by
          rw [Nat.pow_succ] at hb
          omega
        have hsteps := ih (a%b) (b%(a%b)) hbound
        rw [steps,if_neg hz,steps,if_neg hr]
        omega

theorem steps_bound_word (a : Nat) (b : Word) : steps a (value b)≤2*b.length :=
  steps_bound_power a (value b) b.length (word_value_lt_power b)

theorem gcd_step (a b : Nat) : Nat.gcd b (a%b)=Nat.gcd a b := by
  rw [Nat.gcd_comm b (a%b),←Nat.gcd_rec b a,Nat.gcd_comm b a]

/-- A finite-fuel version of the exact same Euclidean recurrence. Returning
none records insufficient fuel rather than changing the numerical operation. -/
def euclidFuel : Nat → Nat → Nat → Option Nat
  | 0,a,b => if b=0 then some a else none
  | fuel+1,a,b => if b=0 then some a else euclidFuel fuel b (a%b)

theorem euclidFuel_correct (fuel a b : Nat) (h : steps a b≤fuel) :
    euclidFuel fuel a b=some (Nat.gcd a b) := by
  induction fuel generalizing a b with
  | zero =>
    by_cases hz : b=0
    · simp [euclidFuel,hz]
    · rw [steps,if_neg hz] at h
      omega
  | succ fuel ih =>
    by_cases hz : b=0
    · simp [euclidFuel,hz]
    · have hstep : steps b (a%b)≤fuel := by
        rw [steps,if_neg hz] at h
        omega
      rw [euclidFuel,if_neg hz,ih b (a%b) hstep,gcd_step]

theorem euclidFuel_power (a b L : Nat) (hb : b<2^L) :
    euclidFuel (2*L) a b=some (Nat.gcd a b) :=
  euclidFuel_correct (2*L) a b (steps_bound_power a b L hb)

theorem euclidFuel_words (a b : Word) :
    euclidFuel (2*b.length) (value a) (value b)=some (Nat.gcd (value a) (value b)) :=
  euclidFuel_correct (2*b.length) (value a) (value b) (steps_bound_word (value a) b)

end ConvexUnfolding.TargetRuntime.EuclidClock
