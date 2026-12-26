module

public import ConvexUnfolding.Polyhedron.Seed.MacroDependencyCover
public import ConvexUnfolding.Polyhedron.Seed.CircuitPattern

/-!
# Actual macro register values from completed checked histories

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0

Successful literal execution fixes every register equation. The actual final
history certificate and checked dependency cover derive ordinary partial
evaluation and every inverse's nonzero denominator, rather than supplying
register values or regularity as correctness fields.
-/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroSeedEvaluation

open CircuitProgram MacroCircuitLift MacroDependencyLayout MacroSeedSafety
  PointwiseEvaluation DividedDifference ExprSafety LiteralStellarBirth
  LiteralStellarHistory LiteralBodyCertificate AnalyticCircuit CircuitPattern
open StellarHistoryJet (Step)

def values (u : Rat) (env : List Node) : Nat → Rat :=
  fun i => PointwiseEvaluation.value u (expressionAt env i)

/-- Pattern-layout semantics is a theorem of the actual instruction execution,
even before ordinary denominator safety is attached. -/
theorem run_pattern_layout (u : Rat) (p : List Instruction) (env : List Node)
    (hr : run [] p=some env) : Layout p u (values u env) := by
  intro i ins hi
  have h := run_numeric_layout u p env hr i ins hi
  cases ins <;> exact h

/-- All premises concern actual executions and the actual final certificate.
Every ordinary inverse denominator and every original seed normal's vertical
component is derived to be nonzero on that certificate's domain. -/
theorem checked_macro_seed_evaluation (env : List Node) (ss : List Step)
    (out : List EFacet) (cert : Certificate)
    (hr : run [] MacroCircuitData.program=some env)
    (ho : history (facets env) ss=some out) (hc : checkBody out=some cert)
    (u : Rat) (hu : InDomain cert.domain u) :
    Layout MacroCircuitData.program u (values u env) ∧
      (∀i a : Nat, MacroCircuitData.program[i]?=some (Instruction.inverse a) → values u env a≠0) ∧
      (∀f, f∈facets env → PointwiseEvaluation.value u f.normal.z≠0) := by
  have hs := checked_macro_roots env ss out cert ho hc u hu
  refine ⟨run_pattern_layout u MacroCircuitData.program env hr,?_,hs.2⟩
  intro i a hi
  exact macro_inverse_nonzero u env hr hs.1 i a hi

/-- Every real emitted register, not only the output roots, has an actual
successful ordinary partial evaluation at the checked parameter. -/
theorem checked_macro_register_evaluation (env : List Node) (ss : List Step)
    (out : List EFacet) (cert : Certificate)
    (hr : run [] MacroCircuitData.program=some env)
    (ho : history (facets env) ss=some out) (hc : checkBody out=some cert)
    (u : Rat) (hu : InDomain cert.domain u) :
    ∀i, i<MacroCircuitData.program.length →
      (expressionAt env i).eval u=some (values u env i) := by
  have hs := checked_macro_roots env ss out cert ho hc u hu
  intro i hi
  exact defined_eval u (expressionAt env i) (macro_all_defined u env hr hs.1 i hi)

end ConvexUnfolding.SectionC.MacroSeedEvaluation
