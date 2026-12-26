module

public import ConvexUnfolding.Machines.RegisteredBitDecision
public import ConvexUnfolding.Nets.Assembly.TargetWitnessCount
public import ConvexUnfolding.Machines.MultiplicativeReduction
public import ConvexUnfolding.Bounds.SourceClassification
public import Complexity.Reductions

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Target membership and classification from the two remaining programs

Every theorem in this module is a conditional transfer. Its hypotheses are
exactly the two still-unconstructed registered objects:

* a polynomial-time transducer on `pairWords bits witness` whose first output
  bit is the unchanged `BinaryTarget.acceptsPadded bits witness`;
* a positive multiplicative reduction from the registered CNS source count
  to the unchanged `BinaryTarget.count`.

Neither hypothesis is discharged here. No target NP or #P membership, no
geometric reduction and no completeness statement is asserted outright. The
statements concern the executable rational target predicate; its independent
real convex-geometric interpretation is a separate obligation.
-/

@[expose] public section
namespace ConvexUnfolding.SectionF.TargetMembership

open Complexity ConvexUnfolding.MachineCounting ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionE

/-- Target NP membership from a registered one-bit verifier transducer. The
witness bound is the framework bound `3*(|bits|+1)`; the count
identity shows the extra lengths add no witness. -/
theorem target_inNP (V : Complexity.Word → Complexity.Word) (hV : PolyTime V)
    (hbit : ∀bits witness : Complexity.Word,
      (V (pairWords bits witness)).headD false=acceptsPadded bits witness) :
    InNP BinaryTarget.language :=
  RegisteredBitDecision.inNP_of_bit_verifier V hV acceptsPadded hbit 3 1 BinaryTarget.language
    TargetWitnessCount.language_iff_framework_witness

/-- Target #P membership from the same transducer, with one accepting path
for each literal accepted padded mask. -/
theorem target_inSharpP (V : Complexity.Word → Complexity.Word) (hV : PolyTime V)
    (hbit : ∀bits witness : Complexity.Word,
      (V (pairWords bits witness)).headD false=acceptsPadded bits witness) :
    InSharpP BinaryTarget.count := by
  apply inSharpP_of_inVerifierSharpP
  obtain ⟨D,hD,hacc⟩ := RegisteredBitDecision.decision_of_polyTime V hV
  refine ⟨D,3,1,acceptsPadded,hD,?_,fun x => (TargetWitnessCount.framework_count_eq x).symm⟩
  intro x w
  rw [hacc,hbit]

/-- NP-hardness of the target language needs only the positive multiplicative
reduction; no target verifier is involved. -/
theorem target_npHard (hred : MultiplicativePolyReduction BinarySource.count BinaryTarget.count) :
    NPHard BinaryTarget.language := by
  have hhard : NPHard (fun bits => 0<BinaryTarget.count bits) :=
    NPHard.of_reduction BinarySource.cns_positive_npComplete.2 hred.to_positiveLanguage
  intro L hL
  obtain ⟨r,hr,hc⟩ := hhard L hL
  exact ⟨r,hr,fun x => (hc x).trans (count_positive_iff (r x))⟩

/-- Binary-metric #P-hardness of the target count from the same reduction. -/
theorem target_binaryMetricSharpPHard
    (hred : MultiplicativePolyReduction BinarySource.count BinaryTarget.count) :
    BinaryMetricSharpPHard BinaryTarget.count :=
  binaryMetricSharpPHard_of_multiplicative CNSVerifier.Full.cns_sharpPComplete.2 hred

/-- The complete formal classification of the executable target predicate,
conditional on exactly the registered verifier transducer and the positive
multiplicative reduction. The counting conclusion is a one-query binary
metric completeness statement, not a parsimonious one. -/
theorem target_classification (V : Complexity.Word → Complexity.Word) (hV : PolyTime V)
    (hbit : ∀bits witness : Complexity.Word,
      (V (pairWords bits witness)).headD false=acceptsPadded bits witness)
    (hred : MultiplicativePolyReduction BinarySource.count BinaryTarget.count) :
    NPComplete BinaryTarget.language ∧ BinaryMetricSharpPComplete BinaryTarget.count :=
  ⟨⟨target_inNP V hV hbit,target_npHard hred⟩,
    ⟨target_inSharpP V hV hbit,target_binaryMetricSharpPHard hred⟩⟩

end ConvexUnfolding.SectionF.TargetMembership
