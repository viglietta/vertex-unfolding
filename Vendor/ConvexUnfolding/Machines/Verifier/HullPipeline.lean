module

public import ConvexUnfolding.Machines.Verifier.HullStreams

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Stages 2 and 3 composed: from the CUN bits to the hull bit

`hullFromBits` runs the registered stream conversion `HullStreams.streamWord`
and the registered hull scan `HullScan.hullWord` on its lists, and returns
one bit (`hullFromBits_polyTime`, all inputs). Meaning, on every input word
(`hullFromBits_spec`):

```
hullFromBits bits =
  [match BinaryTarget.parse bits with
   | some d => hullAccepts (points d) (faceLabels d)
   | none => false]
```

where `hullAccepts vs L` is the hull part of the unchanged `meshFromData`:
`match hullFacets vs with | some fs => decide (fs = L ∧ checkAllSupports vs fs = true) | none => false`.

This is the hull gate of `meshFromData` only. Edges, `checkMesh`, the
traversal, `checkRoute`, the layout and overlap checker and `paddedCheck` are
not here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionG.HullPipeline

open Complexity
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionF.SupportingPlaneProgram
open ConvexUnfolding.SectionG.HullIndexing
open ConvexUnfolding.SectionG.HullScanTools
open ConvexUnfolding.SectionG.StreamTools
open ConvexUnfolding.SectionG.HullConditions
open ConvexUnfolding.SectionG.HullScan
open ConvexUnfolding.SectionG.HullStreams

/-- The stage-2 lists of the stream output, as the stage-3 input. -/
def listsOf (bits : Complexity.Word) : Complexity.Word := secondWord (streamWord bits)

theorem listsOf_polyTime : PolyTime listsOf :=
  polyTime_comp (g:=secondWord) secondWord_polyTime streamWord_polyTime

def hullFromBits : Complexity.Word → Complexity.Word :=
  combine (· && ·) (fun b => firstWord (streamWord b)) (fun b => hullWord (listsOf b))

theorem hullFromBits_polyTime : PolyTime hullFromBits :=
  combine_polyTime _ _ _ (polyTime_comp (g:=firstWord) firstWord_polyTime streamWord_polyTime)
    (polyTime_comp (g:=hullWord) hullWord_polyTime listsOf_polyTime)

theorem hullFromBits_spec (bits : Complexity.Word) :
    hullFromBits bits=[match BinaryTarget.parse bits with
      | some d => hullAccepts (BinaryTarget.points d) (BinaryTarget.faceLabels d)
      | none => false] := by
  rw [hullFromBits,combine_spec]
  cases h : BinaryTarget.parse bits with
  | none => simp [streamWord_none bits h]
  | some d =>
    obtain ⟨ws,rs,he,hvs,hfs⟩ := streamWord_some bits d h
    simp only [listsOf,he,firstWord_pair,secondWord_pair,hullWord_data d hvs hfs,List.headD_cons,
      Bool.true_and]

/-- On a successful parse the bit is exactly `hullFacets (points d) = some (faceLabels d)`. -/
theorem hullFromBits_parsed (bits : Complexity.Word) (d : BinaryTarget.Data)
    (h : BinaryTarget.parse bits=some d) :
    hullFromBits bits=[decide (BinaryTarget.hullFacets (BinaryTarget.points d)=some (BinaryTarget.faceLabels d))] := by
  rw [hullFromBits_spec,h]
  simp only [hullAccepts_eq]

/-! ### Label triples for the edge stage

The edge stage reads a facet word `w` as
`⟨value (firstWord w), value (firstWord (secondWord w)), value (secondWord (secondWord w))⟩`,
i.e. `pairWords a (pairWords b c)` without the area. `labelTriples` maps the
face records of stage 2 to that format. -/

/-- On `pairWords acc x`: prepend `g x`. -/
def mapStep (g : Complexity.Word → Complexity.Word) : Complexity.Word → Complexity.Word :=
  pairWith (fun w => g (secondWord w)) firstWord

/-- `mapWord g (encodeList xs) = encodeList (xs.map g)`. -/
def mapWord (g : Complexity.Word → Complexity.Word) (w : Complexity.Word) : Complexity.Word :=
  revWord (foldWord (mapStep g) (pairWith (constWord []) (fun w => w) w))

theorem foldl_mapStep (g : Complexity.Word → Complexity.Word) (xs acc : List Complexity.Word) :
    xs.foldl (fun a x => mapStep g (pairWords a x)) (encodeList acc)=
      encodeList ((xs.map g).reverse++acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons]
    have : mapStep g (pairWords (encodeList acc) x)=encodeList (g x::acc) := by
      simp [mapStep,pairWith,encodeList]
    rw [this,ih]
    simp

theorem mapWord_spec (g : Complexity.Word → Complexity.Word) (xs : List Complexity.Word) :
    mapWord g (encodeList xs)=encodeList (xs.map g) := by
  have h := foldl_mapStep g xs []
  simp only [List.append_nil] at h
  have h0 : ([] : Complexity.Word)=encodeList [] := rfl
  simp only [mapWord,pairWith,constWord,foldWord_spec]
  rw [h0,h,revWord_spec,List.reverse_reverse]

theorem mapWord_polyTime (g : Complexity.Word → Complexity.Word) (hg : PolyTime g) (e : Nat)
    (hlen : ∀x, (g x).length≤x.length+e) : PolyTime (mapWord g) := by
  have hfold := foldWord_polyTime (mapStep g)
    (pairWith_polyTime _ _ (polyTime_comp (g:=g) hg secondWord_polyTime) firstWord_polyTime)
    2 (2*e+1) (by
      intro acc x
      have := hlen x
      simp only [mapStep,pairWith,firstWord_pair,secondWord_pair,Complexity.pairWords_length]
      omega)
  exact polyTime_comp (g:=revWord) revWord_polyTime
    (polyTime_comp (g:=foldWord (mapStep g)) hfold
      (pairWith_polyTime _ _ (constWord_polyTime []) polyTime_id))

/-- The label triple of a face record. -/
def tripleOf : Complexity.Word → Complexity.Word := pairWith recA (pairWith recB recC)

/-- The facet label read from a triple word (the edge stage's reading). -/
def tripleVal (w : Complexity.Word) : BinaryTarget.FacetLabel :=
  ⟨value (firstWord w),value (firstWord (secondWord w)),value (secondWord (secondWord w))⟩

theorem tripleOf_polyTime : PolyTime tripleOf :=
  pairWith_polyTime _ _ recA_polyTime (pairWith_polyTime _ _ recB_polyTime recC_polyTime)

theorem tripleOf_length (r : Complexity.Word) : (tripleOf r).length≤r.length+2 := by
  have h1 := repair_length r
  have h2 := repair_length (secondWord r)
  have h3 := firstWord_length_le (secondWord (secondWord r))
  simp only [tripleOf,pairWith,recA,recB,recC,Complexity.pairWords_length] at h1 h2 ⊢
  omega

def labelTriples : Complexity.Word → Complexity.Word := mapWord tripleOf

theorem labelTriples_polyTime : PolyTime labelTriples :=
  mapWord_polyTime tripleOf tripleOf_polyTime 2 tripleOf_length

theorem labelTriples_faces {rs : List Complexity.Word} {fcs : List BinaryTarget.FaceCode}
    (hF : FaceList rs fcs) :
    labelTriples (encodeList rs)=encodeList (rs.map tripleOf) ∧
      (rs.map tripleOf).map tripleVal=fcs.map BinaryTarget.FaceCode.label := by
  refine ⟨mapWord_spec _ _,?_⟩
  induction hF with
  | nil => rfl
  | cons hf _ ih =>
    obtain ⟨⟨ha,hb,hc⟩,_⟩ := hf
    simp only [List.map_cons,ih,List.cons.injEq,and_true]
    simp only [tripleVal,tripleOf,pairWith,firstWord_pair,secondWord_pair,ha,hb,hc]

/-- Face label triples from the CUN bits (edge-stage input format). -/
def triplesFromBits (bits : Complexity.Word) : Complexity.Word := labelTriples (secondWord (listsOf bits))

theorem triplesFromBits_polyTime : PolyTime triplesFromBits :=
  polyTime_comp (g:=labelTriples) labelTriples_polyTime
    (polyTime_comp (g:=secondWord) secondWord_polyTime listsOf_polyTime)

theorem triplesFromBits_parsed (bits : Complexity.Word) (d : BinaryTarget.Data)
    (h : BinaryTarget.parse bits=some d) :
    ∃ts, triplesFromBits bits=encodeList ts ∧ ts.map tripleVal=BinaryTarget.faceLabels d := by
  obtain ⟨ws,rs,he,_,hfs⟩ := streamWord_some bits d h
  obtain ⟨e1,e2⟩ := labelTriples_faces hfs
  refine ⟨rs.map tripleOf,?_,e2⟩
  simp only [triplesFromBits,listsOf,he,secondWord_pair,e1]

end ConvexUnfolding.SectionG.HullPipeline
