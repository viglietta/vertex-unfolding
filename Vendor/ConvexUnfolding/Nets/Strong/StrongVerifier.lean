module

public import ConvexUnfolding.Nets.Strong.StrongLayoutW
public import ConvexUnfolding.Nets.Strong.StrongTarget
public import ConvexUnfolding.Machines.Verifier.VerifierFinal
public import ConvexUnfolding.Nets.Assembly.TargetClassificationFromReduction

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The registered strong verifier `V⁺`, membership, and the conditional classification

Module `ConvexUnfolding.Nets.Strong.StrongVerifier`.

`paddedPartS` is the inherited `PaddedAssembly.paddedPart` with the registered
weak tree checker `TreeCheck.checkW` replaced by the registered strong checker
`StrongLayoutW.checkSW`; every other stage is reused unchanged
(`dropBits`, `takeBits`, `isEmptyW`, `allZeroW`, the four literal padding
conditions, and the four stage programs `MeshCheck.parseOkW`,
`EdgeIntegration.frontW`, `MeshRecords.recW`, `EdgeIntegration.edgeCtrW` with
their discharged hypotheses).

Proved, with no hypothesis:

* `VS_polyTime : PolyTime VS`;
* `VS_spec : ∀ bits witness, (VS (pairWords bits witness)).headD false =
  StrongTarget.acceptsPadded bits witness`;
* `strong_inNP : InNP StrongTarget.language`;
* `strong_inSharpP : InSharpP StrongTarget.count`.

Conditional (one hypothesis, an explicit argument):

* `strong_target_classification (hred : MultiplicativePolyReduction
  BinarySource.count StrongTarget.count) :
  NPComplete StrongTarget.language ∧ BinaryMetricSharpPComplete StrongTarget.count`,
  by the same route as `SectionG.TargetClassificationFromReduction`.

The reduction hypothesis is **not** discharged here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Strong.StrongVerifier

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.MachineCounting
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionG.PairOverlap
open ConvexUnfolding.SectionG.LayoutPlace
open ConvexUnfolding.SectionG.PaddedAssembly
open ConvexUnfolding.SectionG.LayoutTools (decide_iff_congr)
open ConvexUnfolding.SectionI.Strong.StrongLayoutW

/-- The four literal padding conditions followed by the strong mask checker. -/
def paddedPartS (front recW edgeCtr : Prog) : Prog :=
  combine (· && ·)
    (combine (· && ·)
      (combine (· && ·)
        (isEmptyW (fun v => dropBits (pairWords (vWit v) (vTriple v))))
        (isEmptyW (fun v => dropBits (pairWords (vTriple v) (vWit v)))))
      (combine (· && ·)
        (isEmptyW (fun v => dropBits (pairWords (vEdge edgeCtr v) (vWit v))))
        (allZeroW (fun v => dropBits (pairWords (vWit v) (vEdge edgeCtr v))))))
    (combine (· && ·) (fun v => front (vMaskInput edgeCtr v))
      (fun v => checkSW (recW (vMaskInput edgeCtr v))))

theorem paddedPartS_polyTime (front recW edgeCtr : Prog) (hf : PolyTime front) (hr : PolyTime recW)
    (he : PolyTime edgeCtr) : PolyTime (paddedPartS front recW edgeCtr) := by
  have hE : PolyTime (vEdge edgeCtr) := polyTime_comp (g:=edgeCtr) he firstWord_polyTime
  have hM : PolyTime (vMask edgeCtr) :=
    polyTime_comp (g:=takeBits) takeBits_polyTime (pairWith_polyTime _ _ secondWord_polyTime hE)
  have hMI : PolyTime (vMaskInput edgeCtr) := pairWith_polyTime _ _ firstWord_polyTime hM
  have hd : ∀ f g : Prog, PolyTime f → PolyTime g → PolyTime (fun v => dropBits (pairWords (f v) (g v))) :=
    fun f g hf hg => polyTime_comp (g:=dropBits) dropBits_polyTime (pairWith_polyTime f g hf hg)
  exact combine_polyTime _ _ _
    (combine_polyTime _ _ _
      (combine_polyTime _ _ _
        (isEmptyW_polyTime _ (hd _ _ secondWord_polyTime vTriple_polyTime))
        (isEmptyW_polyTime _ (hd _ _ vTriple_polyTime secondWord_polyTime)))
      (combine_polyTime _ _ _
        (isEmptyW_polyTime _ (hd _ _ hE secondWord_polyTime))
        (allZeroW_polyTime _ (hd _ _ secondWord_polyTime hE))))
    (combine_polyTime _ _ _ (polyTime_comp (g:=front) hf hMI)
      (polyTime_comp (g:=checkSW) checkSW_polyTime (polyTime_comp (g:=recW) hr hMI)))

def verifierSW (parseOk front recW edgeCtr : Prog) : Prog :=
  combine (· && ·) (fun v => parseOk (firstWord v)) (paddedPartS front recW edgeCtr)

theorem verifierSW_polyTime (parseOk front recW edgeCtr : Prog) (hp : PolyTime parseOk)
    (hf : PolyTime front) (hr : PolyTime recW) (he : PolyTime edgeCtr) :
    PolyTime (verifierSW parseOk front recW edgeCtr) :=
  combine_polyTime _ _ _ (polyTime_comp (g:=parseOk) hp firstWord_polyTime)
    (paddedPartS_polyTime front recW edgeCtr hf hr he)

/-- **Strong assembly lemma**, same stage interfaces as
`PaddedAssembly.verifier_of_stages`. -/
theorem verifierS_of_stages (parseOk front recW edgeCtr : Prog)
    (hp : PolyTime parseOk) (hf : PolyTime front) (hr : PolyTime recW) (he : PolyTime edgeCtr)
    (hparse : ∀ bits : Complexity.Word,
      (parseOk bits).headD false=(BinaryTarget.parseMesh bits).isSome)
    (hedge : ∀ (bits : Complexity.Word) (m : MaskAdapter.Mesh),
      BinaryTarget.parseMesh bits=some m → (edgeCtr bits).length=m.edges.length)
    (hfront : ∀ (bits : Complexity.Word) (m : MaskAdapter.Mesh) (mask : Complexity.Word),
      BinaryTarget.parseMesh bits=some m →
        (front (pairWords bits mask)).headD false=
          (MaskAdapter.checkMesh m && MaskAdapter.checkRoute m mask (MaskAdapter.traversal m mask)))
    (hrec : ∀ (bits : Complexity.Word) (m : MaskAdapter.Mesh) (mask : Complexity.Word),
      BinaryTarget.parseMesh bits=some m →
      (MaskAdapter.checkMesh m && MaskAdapter.checkRoute m mask (MaskAdapter.traversal m mask))=true →
        ∃ ws, recW (pairWords bits mask)=encodeList ws ∧
          Rel2 RepRecord ws (MaskAdapter.records m (MaskAdapter.traversal m mask))) :
    PolyTime (verifierSW parseOk front recW edgeCtr) ∧
    ∀ bits witness : Complexity.Word,
      (verifierSW parseOk front recW edgeCtr (pairWords bits witness)).headD false=
        StrongTarget.acceptsPadded bits witness := by
  refine ⟨verifierSW_polyTime parseOk front recW edgeCtr hp hf hr he, ?_⟩
  intro bits witness
  rw [verifierSW, combine_spec, firstWord_pair, hparse, List.headD_cons]
  cases hm : BinaryTarget.parseMesh bits with
  | none => simp [StrongTarget.acceptsPadded, hm]
  | some m =>
    simp only [Option.isSome_some, Bool.true_and, StrongTarget.acceptsPadded, hm]
    have hE : (vEdge edgeCtr (pairWords bits witness)).length=m.edges.length := by
      simp only [vEdge, firstWord_pair]; exact hedge bits m hm
    have hMI : vMaskInput edgeCtr (pairWords bits witness)=
        pairWords bits (witness.take m.edges.length) := by
      simp only [vMaskInput, vMask, firstWord_pair, secondWord_pair, takeBits_spec, hE]
    rw [paddedPartS, combine_spec, combine_spec, combine_spec, combine_spec, combine_spec]
    simp only [List.headD_cons, isEmptyW_spec, allZeroW_spec, dropBits_spec, vWit, secondWord_pair,
      vTriple_length, hE, hMI, hfront bits m _ hm]
    rw [CountingBridge.paddedCheck, padded_condition]
    have hT : (vTriple (pairWords bits witness)).length=3*bits.length := vTriple_length bits witness
    have hdrop2 : decide ((vTriple (pairWords bits witness)).drop witness.length=[])=
        decide ((List.replicate (3*bits.length) true).drop witness.length=[]) := by
      apply decide_iff_congr
      simp only [List.drop_eq_nil_iff, List.length_replicate, hT]
    have hdrop3 : decide ((vEdge edgeCtr (pairWords bits witness)).drop witness.length=[])=
        decide ((List.replicate m.edges.length true).drop witness.length=[]) := by
      apply decide_iff_congr
      simp only [List.drop_eq_nil_iff, List.length_replicate, hE]
    rw [hdrop2, hdrop3]
    apply band_right
    unfold StrongTarget.check
    by_cases hfr : (MaskAdapter.checkMesh m &&
        MaskAdapter.checkRoute m (witness.take m.edges.length)
          (MaskAdapter.traversal m (witness.take m.edges.length)))=true
    · obtain ⟨ws, hws, hrel⟩ := hrec bits m _ hm hfr
      rw [hws, checkSW_spec ws _ hrel, List.headD_cons]
    · have hfalse : (MaskAdapter.checkMesh m &&
          MaskAdapter.checkRoute m (witness.take m.edges.length)
            (MaskAdapter.traversal m (witness.take m.edges.length)))=false := by
        cases h : (MaskAdapter.checkMesh m &&
          MaskAdapter.checkRoute m (witness.take m.edges.length)
            (MaskAdapter.traversal m (witness.take m.edges.length))) <;> simp_all
      rw [hfalse, Bool.false_and]
      simp only [hfalse, Bool.false_and]

/-! ### The verifier `V⁺` -/

/-- The registered strong verifier transducer `V⁺`. -/
def VS : Complexity.Word → Complexity.Word :=
  verifierSW SectionG.MeshCheck.parseOkW SectionG.EdgeIntegration.frontW SectionG.MeshRecords.recW
    SectionG.EdgeIntegration.edgeCtrW

theorem VS_assembly : PolyTime VS ∧
    ∀ bits witness, (VS (pairWords bits witness)).headD false=StrongTarget.acceptsPadded bits witness :=
  verifierS_of_stages SectionG.MeshCheck.parseOkW SectionG.EdgeIntegration.frontW
    SectionG.MeshRecords.recW SectionG.EdgeIntegration.edgeCtrW
    SectionG.MeshCheck.parseOkW_polyTime SectionG.EdgeIntegration.frontW_polyTime
    SectionG.MeshRecords.recW_polyTime SectionG.EdgeIntegration.edgeCtrW_polyTime
    SectionG.MeshCheck.hparse_discharged SectionG.EdgeIntegration.hedge_discharged
    SectionG.EdgeIntegration.hfront_discharged SectionG.MeshRecords.hrec_discharged

theorem VS_polyTime : PolyTime VS := VS_assembly.1

theorem VS_spec (bits witness : Complexity.Word) :
    (VS (pairWords bits witness)).headD false=StrongTarget.acceptsPadded bits witness :=
  VS_assembly.2 bits witness

/-- NP membership of the strong target language. -/
theorem strong_inNP : InNP StrongTarget.language :=
  SectionF.RegisteredBitDecision.inNP_of_bit_verifier VS VS_polyTime StrongTarget.acceptsPadded VS_spec 3 1
    StrongTarget.language StrongTarget.language_iff_framework_witness

/-- #P membership of the strong target count. -/
theorem strong_inSharpP : InSharpP StrongTarget.count := by
  apply inSharpP_of_inVerifierSharpP
  obtain ⟨D, hD, hacc⟩ := SectionF.RegisteredBitDecision.decision_of_polyTime VS VS_polyTime
  refine ⟨D, 3, 1, StrongTarget.acceptsPadded, hD, ?_, fun x => (StrongTarget.framework_count_eq x).symm⟩
  intro x w
  rw [hacc, VS_spec]

/-! ### Conditional classification -/

theorem strong_npHard (hred : MultiplicativePolyReduction BinarySource.count StrongTarget.count) :
    NPHard StrongTarget.language := by
  have hhard : NPHard (fun bits => 0<StrongTarget.count bits) :=
    NPHard.of_reduction BinarySource.cns_positive_npComplete.2 hred.to_positiveLanguage
  intro L hL
  obtain ⟨r, hr, hc⟩ := hhard L hL
  exact ⟨r, hr, fun x => (hc x).trans (StrongTarget.count_positive_iff (r x))⟩

theorem strong_binaryMetricSharpPHard
    (hred : MultiplicativePolyReduction BinarySource.count StrongTarget.count) :
    BinaryMetricSharpPHard StrongTarget.count :=
  binaryMetricSharpPHard_of_multiplicative CNSVerifier.Full.cns_sharpPComplete.2 hred

/-- **Classification of the strong target**, conditional only on the positive
multiplicative reduction to the strong count. -/
theorem strong_target_classification
    (hred : MultiplicativePolyReduction BinarySource.count StrongTarget.count) :
    NPComplete StrongTarget.language ∧ BinaryMetricSharpPComplete StrongTarget.count :=
  ⟨⟨strong_inNP, strong_npHard hred⟩, ⟨strong_inSharpP, strong_binaryMetricSharpPHard hred⟩⟩

/-- Unconditional membership, restated. -/
theorem strong_membership : InNP StrongTarget.language ∧ InSharpP StrongTarget.count :=
  ⟨strong_inNP, strong_inSharpP⟩

end ConvexUnfolding.SectionI.Strong.StrongVerifier
