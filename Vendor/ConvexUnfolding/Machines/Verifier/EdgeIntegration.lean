module

public import ConvexUnfolding.Machines.Verifier.RouteCheck
public import ConvexUnfolding.Machines.Verifier.HullPipeline

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Connecting stages 4 and 6 to the CUN bits and to `PaddedAssembly.verifier_of_stages`

This module composes the front end of `verifier_hull` (`HullPipeline.triplesFromBits`,
`HullPipeline.listsOf`) with the stage-4 program `EdgeRecords.edgesWord` and the stage-6 program
`RouteCheck.routeCheckW`. It discharges two of the four hypotheses of the conditional assembly
lemma of `verifier_layout`, in exactly the form stated there:

* `edgeCtrW_polyTime`, `hedge_discharged`:
  `parseMesh bits = some m → (edgeCtrW bits).length = m.edges.length`;
* `frontW_polyTime`, `hfront_discharged`:
  `parseMesh bits = some m → (frontW (pairWords bits mask)).headD false =
     (checkMesh m && checkRoute m mask (traversal m mask))`.

`hfront` needs no registered `checkMesh`: when `parseMesh bits = some m`, the unchanged
`meshFromData` has already checked `checkMesh m = true` (`parseMesh_some`).
Also proved: `parseMesh_some`, the decomposition of a successful `parseMesh`, and
`edges_of_parseMesh`, which gives the exact stage-4 output on parsed bits.
-/

@[expose] public section
namespace ConvexUnfolding.SectionG.EdgeIntegration

open Complexity
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionG.EdgeRecords (ctr ctr_length edgeWordOf edgesWord edgesWord_spec edgesWord_polyTime)
open ConvexUnfolding.SectionG.RouteTraversal (countW countW_spec countW_polyTime)
open ConvexUnfolding.SectionG.RouteCheck (routeCheckW routeCheckW_spec routeCheckW_polyTime)
open ConvexUnfolding.BinaryTarget (parse parseMesh meshFromData hullFacets points faceLabels mapPartial
  makeEdge edgeLabels spatialFace)

set_option linter.unusedSimpArgs false

/-- Decomposition of a successful `parseMesh` (pure). -/
theorem parseMesh_some (bits : Word) (m : MaskAdapter.Mesh) (h : parseMesh bits=some m) :
    ∃d es, parse bits=some d ∧ hullFacets (points d)=some (faceLabels d) ∧
      mapPartial (makeEdge (faceLabels d)) (edgeLabels (faceLabels d))=some es ∧
      m=⟨d.faces.map (spatialFace (points d)),es⟩ ∧ MaskAdapter.checkMesh m=true := by
  unfold parseMesh at h
  obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.mp h
  unfold meshFromData at h
  obtain ⟨fs,hfs,h⟩ := Option.bind_eq_some_iff.mp h
  try dsimp at h
  split at h
  next hs =>
    obtain ⟨es,hes,h⟩ := Option.bind_eq_some_iff.mp h
    try dsimp at h
    split at h
    next hc =>
      cases Option.some.inj h
      obtain ⟨hfl,_⟩ := hs
      subst hfl
      exact ⟨d,es,hd,hfs,hes,rfl,hc⟩
    next => simp at h
  next => simp at h

theorem tripleVal_eq : HullPipeline.tripleVal=EdgeLabelSort.facetVal := rfl

/-- Stage-4 output from the CUN bits. -/
def edgeWordsOfBits (bits : Word) : Word := edgesWord (HullPipeline.triplesFromBits bits)

theorem edgeWordsOfBits_polyTime : PolyTime edgeWordsOfBits :=
  polyTime_comp (g:=edgesWord) edgesWord_polyTime HullPipeline.triplesFromBits_polyTime

theorem edges_of_parseMesh (bits : Word) (m : MaskAdapter.Mesh) (h : parseMesh bits=some m) :
    edgeWordsOfBits bits=pairWords [true] (encodeList (m.edges.map edgeWordOf)) := by
  obtain ⟨d,es,hd,_,hes,hm,_⟩ := parseMesh_some bits m h
  obtain ⟨ts,hts,hval⟩ := HullPipeline.triplesFromBits_parsed bits d hd
  rw [tripleVal_eq] at hval
  rw [← hval] at hes
  subst hm
  simp only [edgeWordsOfBits,hts]
  exact (edgesWord_spec ts).2 es hes

/-- A counter word of length `|edges|` (the `edgeCtr` program of `verifier_of_stages`). -/
def edgeCtrW (bits : Word) : Word := countW (secondWord (edgeWordsOfBits bits))

theorem edgeCtrW_polyTime : PolyTime edgeCtrW :=
  polyTime_comp (g:=countW) countW_polyTime (polyTime_comp (g:=secondWord) secondWord_polyTime
    edgeWordsOfBits_polyTime)

theorem hedge_discharged : ∀(bits : Word) (m : MaskAdapter.Mesh), parseMesh bits=some m →
    (edgeCtrW bits).length=m.edges.length := by
  intro bits m h
  simp [edgeCtrW,edges_of_parseMesh bits m h,countW_spec]

/-- A counter word of length `|faces|` from the CUN bits. -/
def faceCtrW (bits : Word) : Word := countW (secondWord (HullPipeline.listsOf bits))

theorem faceCtrW_polyTime : PolyTime faceCtrW :=
  polyTime_comp (g:=countW) countW_polyTime (polyTime_comp (g:=secondWord) secondWord_polyTime
    HullPipeline.listsOf_polyTime)

theorem faceCtrW_parsed (bits : Word) (d : BinaryTarget.Data) (h : parse bits=some d) :
    faceCtrW bits=ctr d.faces.length := by
  obtain ⟨ws,rs,he,_,hF⟩ := HullStreams.streamWord_some bits d h
  simp only [faceCtrW,HullPipeline.listsOf,he,secondWord_pair,countW_spec,
    HullScanTools.RepList.length_eq hF]

/-- The `front` program of `verifier_of_stages`, on `pairWords bits mask`. -/
def frontW (w : Word) : Word :=
  routeCheckW (pairWords (faceCtrW (firstWord w))
    (pairWords (secondWord (edgeWordsOfBits (firstWord w))) (secondWord w)))

theorem frontW_polyTime : PolyTime frontW :=
  polyTime_comp (g:=routeCheckW) routeCheckW_polyTime
    (pairWith_polyTime _ _ (polyTime_comp (g:=faceCtrW) faceCtrW_polyTime firstWord_polyTime)
      (pairWith_polyTime _ _ (polyTime_comp (g:=fun b => secondWord (edgeWordsOfBits b))
        (polyTime_comp (g:=secondWord) secondWord_polyTime edgeWordsOfBits_polyTime) firstWord_polyTime)
        secondWord_polyTime))

theorem frontW_spec (bits mask : Word) (m : MaskAdapter.Mesh) (h : parseMesh bits=some m) :
    frontW (pairWords bits mask)=[MaskAdapter.checkRoute m mask (MaskAdapter.traversal m mask)] := by
  obtain ⟨d,es,hd,_,_,hm,_⟩ := parseMesh_some bits m h
  have hf : faceCtrW bits=ctr m.faces.length := by
    rw [faceCtrW_parsed bits d hd,hm]; simp
  simp only [frontW,firstWord_pair,secondWord_pair,hf,edges_of_parseMesh bits m h]
  exact routeCheckW_spec m mask

theorem hfront_discharged : ∀(bits : Word) (m : MaskAdapter.Mesh) (mask : Word), parseMesh bits=some m →
    (frontW (pairWords bits mask)).headD false=
      (MaskAdapter.checkMesh m && MaskAdapter.checkRoute m mask (MaskAdapter.traversal m mask)) := by
  intro bits m mask h
  obtain ⟨_,_,_,_,_,_,hc⟩ := parseMesh_some bits m h
  rw [frontW_spec bits mask m h,hc]
  simp

end ConvexUnfolding.SectionG.EdgeIntegration
