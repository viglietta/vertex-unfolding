module

public import ConvexUnfolding.Machines.Verifier.Registers
import Lean.Elab.Tactic.Omega

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Exact bounded certificate counting for every literal CNS source word. The
declared variable count, including unused variables, fixes the certificate
length. Malformed words have no accepted certificates.
-/

@[expose] public section
namespace ConvexUnfolding.CNSVerifier.Full

open Complexity
open ConvexUnfolding.CountingSource ConvexUnfolding.CountingBridge
open ConvexUnfolding.MachineCounting

def check (bits w : Word) : Bool :=
  match BinarySource.parse bits with
  | none => false
  | some s => decide (w.length=s.variables) && satWordCheck s.clauses w

theorem check_iff (bits w : Word) : check bits w=true ↔
    ∃s, BinarySource.parse bits=some s ∧ w.length=s.variables ∧ satWordCheck s.clauses w=true := by
  cases hp : BinarySource.parse bits with
  | none => simp [check,hp]
  | some s => simp [check,hp]

theorem witness_bound (bits w : Word) (h : check bits w=true) :
    w.length≤powerBound 1 1 bits.length := by
  obtain ⟨s,hp,hlen,_⟩ := (check_iff bits w).mp h
  have hb := BinarySource.parse_size_bound bits s hp
  simp only [powerBound_eq,Nat.pow_one,Nat.one_mul]
  omega

theorem bounded_check_count (bits : Word) :
    countBounded (powerBound 1 1 bits.length) (check bits)=BinarySource.count bits := by
  cases hp : BinarySource.parse bits with
  | none =>
    simp only [BinarySource.count,hp]
    have hz : ∀w, check bits w=false := by intro w; simp [check,hp]
    simp only [countBounded,hz,Bool.false_eq_true,ite_false]
    induction powerBound 1 1 bits.length with
    | zero => rfl
    | succ n ih => simp [sumBounded,ih]
  | some s =>
    simp only [BinarySource.count,hp]
    change countBounded _ _=countWords s.variables (satWordCheck s.clauses)
    apply countBounded_countWords_bijection
    refine {
      forward := fun w => ⟨w.val,?_,?_⟩
      backward := fun w => ⟨w.val,?_,?_⟩
      backward_forward := fun _ => Subtype.ext rfl
      forward_backward := fun _ => Subtype.ext rfl }
    · have hw := w.property.2
      exact (by simpa [check,hp] using hw : w.val.length=s.variables ∧ satWordCheck s.clauses w.val=true).1
    · have hw := w.property.2
      exact (by simpa [check,hp] using hw : w.val.length=s.variables ∧ satWordCheck s.clauses w.val=true).2
    · have hb := BinarySource.parse_size_bound bits s hp
      have hw := w.property.1
      simp only [powerBound_eq,Nat.pow_one,Nat.one_mul]
      omega
    · simp [check,hp,w.property.1,w.property.2]

end ConvexUnfolding.CNSVerifier.Full
