module

public import ConvexUnfolding.Machines.Verifier.VerifierFinal
public import ConvexUnfolding.Nets.Assembly.TargetMembership

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The target classification from one remaining object

This module instantiates it.

The single remaining hypothesis is `MultiplicativePolyReduction
BinarySource.count BinaryTarget.count`. It contains the whole geometric
construction, its validity, the all-mask fiber equation, the positive factor
and the registered running time of the query and factor programs. The
statements concern the executable rational target predicate.
-/

@[expose] public section
namespace ConvexUnfolding.SectionG.TargetClassificationFromReduction

open Complexity ConvexUnfolding.MachineCounting ConvexUnfolding.BinaryTarget

/-- The formal classification of the executable target, conditional only on the
positive multiplicative reduction. The counting conclusion is one-query binary
metric completeness, not parsimonious completeness. -/
theorem target_classification
    (hred : MultiplicativePolyReduction BinarySource.count BinaryTarget.count) :
    NPComplete BinaryTarget.language ∧ BinaryMetricSharpPComplete BinaryTarget.count :=
  SectionF.TargetMembership.target_classification VerifierFinal.V VerifierFinal.V_polyTime
    VerifierFinal.V_spec hred

/-- Unconditional membership, restated next to the conditional classification. -/
theorem target_membership :
    InNP BinaryTarget.language ∧ InSharpP BinaryTarget.count :=
  ⟨VerifierFinal.target_inNP,VerifierFinal.target_inSharpP⟩

end ConvexUnfolding.SectionG.TargetClassificationFromReduction
