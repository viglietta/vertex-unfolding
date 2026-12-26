module

public import ConvexUnfolding.Formula.TraceCore
public import ConvexUnfolding.Formula.ParsimoniousVerifier
import Lean.Elab.Tactic.Omega

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

The trace verifier is an actual registered single-tape machine obtained by the
verified finite-stack compiler. Its all-input running time is proved from
counted executions of pair parsing, symbol expansion, and `traceCore`.
-/

@[expose] public section

namespace ConvexUnfolding.MachineCounting

open Complexity Complexity.StackProgram
open Complexity.StackMachine (Registers set)

def traceVerifierProgram (M : NMachine) :=
  StackProgram.seq StackPair.unpack (StackProgram.seq (StackWords.transfer (k := 6) 0 2)
    (StackProgram.seq (NTM.expand (k := 6) 2 3) (traceCore M (k := 6) 1 4 3)))

def traceVerifierEncoding (M : NMachine) :=
  StackPair.unpackEncoding.sum ((Encoding.fin 3).sum ((Encoding.fin 5).sum (traceEncoding M)))

def traceVerifierStack (M : NMachine) : StackMachine.Machine :=
  compile (traceVerifierProgram M) (traceVerifierEncoding M)

def traceVerifierMachine (M : NMachine) : Machine :=
  StackCompile.compile (traceVerifierStack M)

def traceVerifierTime (n : Nat) : Nat := 9 * n + 16

theorem traceVerifier_stack_runs (M : NMachine) (word : Word) :
    ∃ time decision registers, time ≤ traceVerifierTime word.length ∧
      StackMachine.runInput (traceVerifierStack M) time word = some (decision, registers) ∧
      ∀ x y, word = pairWords x y →
        decision = traceAccept M y M.start (Tape.ofInput x) := by
  obtain ⟨t, out, ht, he, hout⟩ := StackPair.unpack_runs word
  cases hp : StackPair.decodePair word with
  | none =>
    rw [hp] at he
    have hf := exec_seq_failure StackPair.unpack
      (StackProgram.seq (StackWords.transfer (k := 6) 0 2)
        (StackProgram.seq (NTM.expand (k := 6) 2 3) (traceCore M (k := 6) 1 4 3))) he
    refine ⟨t, false, out, ?_, compile_exec (traceVerifierEncoding M) hf, ?_⟩
    · unfold traceVerifierTime; omega
    · intro x y hxy
      rw [hxy, StackPair.decodePair_pairWords] at hp
      cases hp
  | some pair =>
    obtain ⟨x, y⟩ := pair
    rw [hp] at he
    have hword : word = pairWords x y := (StackPair.decodePair_eq_some_iff word x y).mp hp
    have hlen : x.length + y.length ≤ word.length := by
      rw [hword, pairWords_length]; omega
    rw [hout x y hp] at he
    have htr := StackWords.exec_transfer (k := 6) 0 2 (by decide) (StackPair.unpacked x y)
    let r₁ := set (set (StackPair.unpacked x y) 0 []) 2
      ((StackPair.unpacked x y 0).reverse ++ StackPair.unpacked x y 2)
    have hr₁ : r₁ 2 = x.reverse := by
      simp [r₁, StackPair.unpacked, StackPair.input, StackPair.certificate]
    have hex := NTM.exec_expand (k := 6) 2 3 (by decide) x.reverse r₁ hr₁
    let r₂ := set (set r₁ 2 []) 3
      (TapeToStacks.symbols (x.reverse.reverse.map Symbol.bit) ++ r₁ 3)
    obtain ⟨time, r', htime, hcore⟩ := traceCore_runs M (k := 6) 1 4 3
      (by decide) (by decide) (by decide) y x r₂
      (by simp [r₂, r₁, StackPair.unpacked, StackPair.input, StackPair.certificate])
      (by simp [r₂, r₁, StackPair.unpacked, StackPair.input, StackPair.certificate])
      (by simp [r₂, r₁, StackPair.unpacked, StackPair.input, StackPair.certificate])
    have hall := exec_seq _ _ he (exec_seq _ _ htr (exec_seq _ _ hex hcore))
    refine ⟨_, _, r', ?_, compile_exec (traceVerifierEncoding M) hall, ?_⟩
    · have hx : (StackPair.unpacked x y 0).length = x.length := by
        simp [StackPair.unpacked, StackPair.input]
      rw [hx]
      simp only [List.length_reverse]
      unfold traceVerifierTime
      omega
    · intro x' y' hxy
      rw [hxy, StackPair.decodePair_pairWords] at hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
      rfl

theorem traceVerifierTime_polynomial : PolynomialBound traceVerifierTime :=
  ((PolynomialBound.constant 9).mul PolynomialBound.identity).add
    (PolynomialBound.constant 16)

/-- Unconditional polynomial-time implementation of trace acceptance: the
simulated nondeterministic machine need not be total. -/
theorem traceVerifierMachine_spec (M : NMachine) :
    PolynomialTimeMachine (traceVerifierMachine M) ∧
      ∀ x y, Accepts (traceVerifierMachine M) (pairWords x y) ↔
        traceAccept M y M.start (Tape.ofInput x) = true := by
  constructor
  · apply StackCompile.polynomialTimeMachine_of_stack (traceVerifierStack M)
      traceVerifierTime traceVerifierTime_polynomial
    intro word
    obtain ⟨time, decision, registers, ht, hr, _⟩ := traceVerifier_stack_runs M word
    exact ⟨time, decision, registers, ht, hr⟩
  · intro x y
    obtain ⟨time, decision, registers, _, hr, hspec⟩ := traceVerifier_stack_runs M (pairWords x y)
    unfold traceVerifierMachine
    rw [StackCompile.accepts_iff (traceVerifierStack M) (pairWords x y)
      ⟨time, decision, registers, hr⟩]
    rw [← hspec x y rfl]
    constructor
    · rintro ⟨time', registers', hr'⟩
      have heq := StackMachine.run_deterministic (traceVerifierStack M) _ hr hr'
      exact (Prod.mk.inj heq).1
    · intro hd
      subst decision
      exact ⟨time, registers, hr⟩

def BoundedTrace (M : NMachine) (bound : Nat) (input : Word) :=
  {cs : Word // cs.length ≤ bound ∧ traceAccept M cs M.start (Tape.ofInput input) = true}

def traceWitness_bijection (M : NMachine) (wc wk : Nat) (input : Word) :
    ConvexUnfolding.CountingSource.SolutionBijection
      (BoundedTrace M (powerBound wc wk input.length) input)
      (VerifierWitness (traceVerifierMachine M) wc wk input) where
  forward cs := ⟨cs.val, cs.property.1,
    ((traceVerifierMachine_spec M).2 input cs.val).mpr cs.property.2⟩
  backward cs := ⟨cs.val, cs.property.1,
    ((traceVerifierMachine_spec M).2 input cs.val).mp cs.property.2⟩
  backward_forward _ := Subtype.ext rfl
  forward_backward _ := Subtype.ext rfl

/-- Every bounded actual instruction trace is represented by exactly one
satisfying assignment of an actually polynomial-time emitted Cook--Levin CNF.
No assumed compiler correctness or assumed verifier runtime is a premise. -/
theorem registered_trace_parsimonious (M : NMachine) (wc wk : Nat) :
    ∃ rc rk,
      PolyTime (CookLevinEmitter.verifierWord (traceVerifierMachine M) wc wk rc rk) ∧
      PolynomialBound (verifierVariables (traceVerifierMachine M) wc wk rc rk) ∧
      ∀ input, Nonempty (ConvexUnfolding.CountingSource.SolutionBijection
        (BoundedTrace M (powerBound wc wk input.length) input)
        (ConvexUnfolding.CountingSource.FiniteSatSolution
          (verifierVariables (traceVerifierMachine M) wc wk rc rk input.length)
          (emittedCNF (traceVerifierMachine M) wc wk rc rk input))) := by
  obtain ⟨rc, rk, hp, hv, hb⟩ := registered_verifier_parsimonious
    (traceVerifierMachine M) wc wk (traceVerifierMachine_spec M).1
  refine ⟨rc, rk, hp, hv, ?_⟩
  intro input
  obtain ⟨b⟩ := hb input
  exact ⟨bijectionTrans (traceWitness_bijection M wc wk input) b⟩

end ConvexUnfolding.MachineCounting
