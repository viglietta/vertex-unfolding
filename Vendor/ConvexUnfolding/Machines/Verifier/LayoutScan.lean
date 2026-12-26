module

public import ConvexUnfolding.Machines.Verifier.LayoutTools

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Registered all-pairs layout scan (`checkLayout`)

`layoutW` takes `encodeList` of placed planar triangles (each in the format of
`PairOverlap.RepTri`). Proved:

* `layoutW_polyTime : PolyTime layoutW` on every input word;
* `layoutW_spec`: if the list represents `(List.range F).map q` elementwise,
  then `layoutW` returns exactly `[RationalDevelopmentCertificate.checkLayout F q]`
  for the unchanged inherited definition at `K = Rat`: the nondegeneracy test of
  every face, and for every ordered pair of positions `i ≠ j` the complete
  inherited pair classifier (`PairOverlap.checkPairW_spec`). Positions are unary
  counters and `i = j` is decided by exact counter comparison.

-/

@[expose] public section
namespace ConvexUnfolding.SectionG.LayoutScan

open Complexity
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionF.SupportingPlaneProgram
open ConvexUnfolding.SectionG.PairOverlap
open ConvexUnfolding.SectionG.LayoutTools
open ConvexUnfolding.TriangleSemantics

/-- Inner test on `pairWords (pairWords (pairWords ci x) cj) y`. -/
def innerL : Prog :=
  combine (· || ·)
    (ctrEq (fun v => firstWord (firstWord (firstWord v))) (fun v => secondWord (firstWord v)))
    (fun v => checkPairW (pairWords (secondWord (firstWord (firstWord v))) (secondWord v)))

theorem innerL_polyTime : PolyTime innerL :=
  combine_polyTime _ _ _
    (ctrEq_polyTime _ _ (firstWord_polyTime.comp (firstWord_polyTime.comp firstWord_polyTime))
      (secondWord_polyTime.comp firstWord_polyTime))
    (polyTime_comp (g:=checkPairW) checkPairW_polyTime
      (pairWith_polyTime _ _
        (secondWord_polyTime.comp (firstWord_polyTime.comp firstWord_polyTime))
        secondWord_polyTime))

/-- Outer test on `pairWords (pairWords list ci) x`. -/
def outerL : Prog :=
  combine (· && ·) (nonzero (triOrientW secondWord))
    (fun v => allIdxW innerL
      (pairWords (pairWords (secondWord (firstWord v)) (secondWord v)) (firstWord (firstWord v))))

theorem outerL_polyTime : PolyTime outerL :=
  combine_polyTime _ _ _ (nonzero_polyTime _ (triOrientW_polyTime _ secondWord_polyTime))
    (polyTime_comp (g:=allIdxW innerL) (allIdxW_polyTime innerL innerL_polyTime)
      (pairWith_polyTime _ _
        (pairWith_polyTime _ _ (secondWord_polyTime.comp firstWord_polyTime) secondWord_polyTime)
        (firstWord_polyTime.comp firstWord_polyTime)))

/-- The registered all-pairs scan on `encodeList` of placed triangles. -/
def layoutW : Prog := fun w => allIdxW outerL (pairWords w w)

theorem layoutW_polyTime : PolyTime layoutW :=
  polyTime_comp (g:=allIdxW outerL) (allIdxW_polyTime outerL outerL_polyTime) duplicate_polyTime

theorem getD_range_map {β : Type} (F : Nat) (q : Nat → β) (d : β) (i : Nat) (hi : i<F) :
    ((List.range F).map q).getD i d=q i := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Exact agreement with the unchanged inherited layout check. -/
theorem layoutW_spec (qsW : List Complexity.Word) (F : Nat) (q : Nat → Triangle Rat)
    (h : Rel2 RepTri qsW ((List.range F).map q)) :
    layoutW (encodeList qsW)=[RationalDevelopmentCertificate.checkLayout F q] := by
  have hlen : qsW.length=F := by simpa using LayoutTools.Rel2.length_eq h
  have hrep : ∀ i, i<F → RepTri (qsW.getD i []) (q i) := by
    intro i hi
    have := LayoutTools.Rel2.getD h [] (q 0) i (by omega)
    rwa [getD_range_map F q _ i hi] at this
  rw [layoutW, allIdxW_spec, idxAll_range, hlen, RationalDevelopmentCertificate.checkLayout]
  apply congrArg (fun b => [b])
  apply range_all_congr
  intro i hi
  rw [Nat.zero_add, outerL, combine_spec]
  have hx : RepTri (secondWord (pairWords (pairWords (encodeList qsW) (List.replicate i true))
      (qsW.getD i []))) (q i) := by rw [secondWord_pair]; exact hrep i hi
  rw [nonzero_spec (triOrientW_rep (T:=secondWord) hx)]
  have hnd : decide (orient (q i).a (q i).b (q i).c≠0)=
      decide (RationalDevelopmentCertificate.Nondegenerate (q i)) := decide_iff_congr Iff.rfl
  rw [List.headD_cons, hnd]
  apply congrArg (fun b => decide (RationalDevelopmentCertificate.Nondegenerate (q i)) && b)
  rw [firstWord_pair, firstWord_pair, secondWord_pair, secondWord_pair, allIdxW_spec,
    idxAll_range, hlen, List.headD_cons]
  apply range_all_congr
  intro j hj
  rw [Nat.zero_add, innerL, combine_spec, ctrEq_spec _ _ _ i j (by simp) (by simp)]
  simp only [firstWord_pair, secondWord_pair, List.headD_cons]
  rw [checkPairW_spec _ _ (q i) (q j) (hrep i hi) (hrep j hj), List.headD_cons]

end ConvexUnfolding.SectionG.LayoutScan
