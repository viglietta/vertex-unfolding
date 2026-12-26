module

public import ConvexUnfolding.Formula.ParsimoniousTableau
public import Complexity.CookLevinEmitter
public import Complexity.StackTableauMachineBounds
import Lean.Elab.Tactic.Omega

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

A parsimonious Cook--Levin theorem for the registered single-tape verifier and
the registered, actually compiled polynomial-time clause emitter. The output
uses the foundation's SAT serialization. Conversion to the project's distinct
CNS-v1 declared-variable serialization is a separate machine obligation.
-/

@[expose] public section

namespace ConvexUnfolding.MachineCounting

open Complexity
open ConvexUnfolding.CountingSource

def emittedCNF (M : Machine) (wc wk rc rk : Nat) (input : Word) : SAT.CNF :=
  (CookLevinEmitter.verifierProgram M wc wk rc rk).emit input
    (CookLevinEmitter.inputEnv input)

def verifierVariables (M : Machine) (wc wk rc rk n : Nat) : Nat :=
  ((powerBound rc rk n + 1) *
    (2 * (2 * n + 1 + powerBound wc wk n + 2 * powerBound rc rk n + 1) + 1)) *
    (M.states + 4)

theorem verifierVariables_eq (M : Machine) (wc wk rc rk : Nat) (input : Word) :
    verifierVariables M wc wk rc rk input.length =
      compileVariables M (powerBound rc rk input.length) (CookLevin.verifierPrefix input)
        (powerBound wc wk input.length) := by
  simp only [verifierVariables, compileVariables, CookLevin.windowWidth,
    CookLevin.verifierPrefix_length]

theorem verifierVariables_polynomial (M : Machine) (wc wk rc rk : Nat) :
    PolynomialBound (verifierVariables M wc wk rc rk) := by
  have hc := PolynomialBound.power rc rk
  have hw := PolynomialBound.power wc wk
  have ht := (PolynomialBound.constant 2).mul PolynomialBound.identity
  have hwidth := (((ht.add (PolynomialBound.constant 1)).add hw).add
    ((PolynomialBound.constant 2).mul hc)).add (PolynomialBound.constant 1)
  exact ((hc.add (PolynomialBound.constant 1)).mul
    (((PolynomialBound.constant 2).mul hwidth).add (PolynomialBound.constant 1))).mul
    (PolynomialBound.constant (M.states + 4))

/-- An actual single-tape machine computes this exact serialized CNF with a
proved polynomial instruction bound, supplied by the unchanged foundation. -/
theorem verifierWord_polyTime (M : Machine) (wc wk rc rk : Nat) :
    PolyTime (CookLevinEmitter.verifierWord M wc wk rc rk) :=
  StackTableauEmitter.polyTime_emitter (CookLevinEmitter.verifierProgram M wc wk rc rk)

noncomputable def emitted_bijection (M : Machine) (wc wk rc rk : Nat) (input : Word) :
    SolutionBijection
      (AcceptedWitness M (powerBound rc rk input.length) (CookLevin.verifierPrefix input)
        (powerBound wc wk input.length))
      (FiniteSatSolution (verifierVariables M wc wk rc rk input.length)
        (emittedCNF M wc wk rc rk input)) := by
  rw [verifierVariables_eq]
  exact bijectionTrans
    (compile_bijection M (powerBound rc rk input.length) (CookLevin.verifierPrefix input)
      (powerBound wc wk input.length))
    (bijectionSymm (equivalent_bijection _ _ _
      (CookLevinEmitter.verifierProgram_correct M wc wk rc rk input)))

/-- The certificate universe from the registered `InNP` definition, retaining
all distinct certificate lengths and using the actual unbounded `Accepts`. -/
def VerifierWitness (M : Machine) (wc wk : Nat) (input : Word) :=
  {w : Word // w.length ≤ powerBound wc wk input.length ∧ Accepts M (pairWords input w)}

theorem paired_accepts_at_monomial (M : Machine) (tc tk wc wk : Nat)
    (hM : ∀ input : Word, ∃ time decision tape,
      time ≤ powerBound tc tk input.length ∧ runInput M time input = some (decision, tape))
    (input witness : Word) (hw : witness.length ≤ powerBound wc wk input.length) :
    Accepts M (pairWords input witness) ↔
      ∃ tape, runInput M
        (powerBound (tc * (wc + 4) ^ tk) ((wk + 1) * tk) input.length)
        (pairWords input witness) = some (true, tape) := by
  constructor
  · intro ha
    obtain ⟨tape, ht⟩ := (paired_accepts_iff_at_clock M tc tk wc wk hM input witness hw).mp ha
    exact ⟨tape, run_mono M (verifierClock_le_powerBound tc tk wc wk input.length)
      (initial M (pairWords input witness)) _ ht⟩
  · rintro ⟨tape, ht⟩
    exact ⟨_, tape, ht⟩

def clockedWitness_bijection (M : Machine) (wc wk tc tk : Nat)
    (hM : ∀ input : Word, ∃ time decision tape,
      time ≤ powerBound tc tk input.length ∧ runInput M time input = some (decision, tape))
    (input : Word) :
    SolutionBijection (VerifierWitness M wc wk input)
      (AcceptedWitness M
        (powerBound (tc * (wc + 4) ^ tk) ((wk + 1) * tk) input.length)
        (CookLevin.verifierPrefix input) (powerBound wc wk input.length)) where
  forward w := ⟨w.val, w.property.1, by
    rw [CookLevin.verifierPrefix_append]
    exact (paired_accepts_at_monomial M tc tk wc wk hM input w.val w.property.1).mp w.property.2⟩
  backward w := ⟨w.val, w.property.1, by
    apply (paired_accepts_at_monomial M tc tk wc wk hM input w.val w.property.1).mpr
    simpa only [CookLevin.verifierPrefix_append] using w.property.2⟩
  backward_forward _ := Subtype.ext rfl
  forward_backward _ := Subtype.ext rfl

noncomputable def registered_verifier_bijection (M : Machine) (wc wk tc tk : Nat)
    (hM : ∀ input : Word, ∃ time decision tape,
      time ≤ powerBound tc tk input.length ∧ runInput M time input = some (decision, tape))
    (input : Word) :
    SolutionBijection (VerifierWitness M wc wk input)
      (FiniteSatSolution
        (verifierVariables M wc wk (tc * (wc + 4) ^ tk) ((wk + 1) * tk) input.length)
        (emittedCNF M wc wk (tc * (wc + 4) ^ tk) ((wk + 1) * tk) input)) :=
  bijectionTrans (clockedWitness_bijection M wc wk tc tk hM input)
    (emitted_bijection M wc wk (tc * (wc + 4) ^ tk) ((wk + 1) * tk) input)

/-- Counting Cook--Levin for every actual registered polynomial-time verifier.
The same actual output machine is polynomial time, its declared variable bound
is polynomial, and each input has an explicit two-sided solution bijection. -/
theorem registered_verifier_parsimonious (M : Machine) (wc wk : Nat)
    (hM : PolynomialTimeMachine M) :
    ∃ rc rk,
      PolyTime (CookLevinEmitter.verifierWord M wc wk rc rk) ∧
      PolynomialBound (verifierVariables M wc wk rc rk) ∧
      ∀ input, Nonempty (SolutionBijection (VerifierWitness M wc wk input)
        (FiniteSatSolution (verifierVariables M wc wk rc rk input.length)
          (emittedCNF M wc wk rc rk input))) := by
  obtain ⟨tc, tk, hclock⟩ := hM
  refine ⟨tc * (wc + 4) ^ tk, (wk + 1) * tk, verifierWord_polyTime _ _ _ _ _,
    verifierVariables_polynomial _ _ _ _ _, ?_⟩
  intro input
  exact ⟨registered_verifier_bijection M wc wk tc tk hclock input⟩

end ConvexUnfolding.MachineCounting
