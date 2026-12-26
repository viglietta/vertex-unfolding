module

public import ConvexUnfolding.Machines.Verifier.MeshCheck

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The registered verifier for `acceptsPadded`, unconditionally

This module instantiates the conditional assembly lemma `PaddedAssembly.verifier_of_stages`
 with four registered programs and the four discharged hypotheses:
* `MeshCheck.parseOkW` and `MeshCheck.hparse_discharged`;
* `EdgeIntegration.frontW` and `EdgeIntegration.hfront_discharged`;
* `MeshRecords.recW` and `MeshRecords.hrec_discharged`;
* `EdgeIntegration.edgeCtrW` and `EdgeIntegration.hedge_discharged`.

Proved here, with no hypothesis:
* `V_polyTime : PolyTime V`;
* `V_spec : ∀ bits witness, (V (pairWords bits witness)).headD false = BinaryTarget.acceptsPadded bits witness`;
* `target_inNP : InNP BinaryTarget.language` and `target_inSharpP : InSharpP BinaryTarget.count`,
  through the inherited `TargetMembership` transfers.

These are statements about the unchanged executable rational target. NP-hardness, the
multiplicative counting reduction, and the real-geometric interpretation are separate and are
not asserted here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionG.VerifierFinal

open Complexity

/-- The registered verifier transducer. -/
def V : Word → Word :=
  PaddedAssembly.verifierW MeshCheck.parseOkW EdgeIntegration.frontW MeshRecords.recW EdgeIntegration.edgeCtrW

theorem V_assembly : PolyTime V ∧
    ∀ bits witness, (V (pairWords bits witness)).headD false=BinaryTarget.acceptsPadded bits witness :=
  PaddedAssembly.verifier_of_stages MeshCheck.parseOkW EdgeIntegration.frontW MeshRecords.recW
    EdgeIntegration.edgeCtrW MeshCheck.parseOkW_polyTime EdgeIntegration.frontW_polyTime
    MeshRecords.recW_polyTime EdgeIntegration.edgeCtrW_polyTime MeshCheck.hparse_discharged
    EdgeIntegration.hedge_discharged EdgeIntegration.hfront_discharged MeshRecords.hrec_discharged

theorem V_polyTime : PolyTime V := V_assembly.1

theorem V_spec (bits witness : Word) :
    (V (pairWords bits witness)).headD false=BinaryTarget.acceptsPadded bits witness :=
  V_assembly.2 bits witness

theorem target_inNP : InNP BinaryTarget.language :=
  PaddedAssembly.target_inNP_of_stages MeshCheck.parseOkW EdgeIntegration.frontW MeshRecords.recW
    EdgeIntegration.edgeCtrW MeshCheck.parseOkW_polyTime EdgeIntegration.frontW_polyTime
    MeshRecords.recW_polyTime EdgeIntegration.edgeCtrW_polyTime MeshCheck.hparse_discharged
    EdgeIntegration.hedge_discharged EdgeIntegration.hfront_discharged MeshRecords.hrec_discharged

theorem target_inSharpP : MachineCounting.InSharpP BinaryTarget.count :=
  PaddedAssembly.target_inSharpP_of_stages MeshCheck.parseOkW EdgeIntegration.frontW MeshRecords.recW
    EdgeIntegration.edgeCtrW MeshCheck.parseOkW_polyTime EdgeIntegration.frontW_polyTime
    MeshRecords.recW_polyTime EdgeIntegration.edgeCtrW_polyTime MeshCheck.hparse_discharged
    EdgeIntegration.hedge_discharged EdgeIntegration.hfront_discharged MeshRecords.hrec_discharged

end ConvexUnfolding.SectionG.VerifierFinal
