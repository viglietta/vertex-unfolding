module

public import ConvexUnfolding.Machines.Verifier.HullConditions
public import ConvexUnfolding.Input.HullVertices

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The registered hull scan

Input word: `pairWords (encodeList ws) (encodeList rs)`, where `ws` are vertex
words and `rs`
are face records `pairWords a (pairWords b (pairWords c area))` whose label
fields are binary words read by `BinaryArithmetic.value` (the area field is
not read here).

`hullWord` is one registered transducer; `hullWord_polyTime` holds on every
input word. On represented inputs (`PointList ws vs`, `LabelList rs L`)

```
hullWord (pairWords (encodeList ws) (encodeList rs)) = [decide (hullFacets vs = some L)]
```

(`hullWord_spec`), and, with the redundant support check of `meshFromData`,
`= [hullAccepts vs L]` where `hullAccepts vs L` is
`match hullFacets vs with | some fs => decide (fs = L ∧ checkAllSupports vs fs = true) | none => false`
(`hullWord_accepts`). For parsed data, `hullWord_data` states it for
`points d` and `faceLabels d`.

The bit is the conjunction of seven registered scans, matching
`HullConditions.hullFacets_eq_some_iff`: length at least four, `Nodup` of the
points (pairwise rational inequality), `fullDimension` (first-match search and
existential scan exactly as the original `find?`/`any`), lexicographic strict
order of the face labels, per-face bounds/`supporting`/`exactlyThreeZeros`
(using the Stage 1 binary-label lookup), vertex coverage, and the triple scan
over all `a < b < c < n` requiring every supporting candidate to be listed.
The candidate list itself is never materialized.

Not done here: conversion of the CUN stream into these lists (stage 2), and
everything after the hull (edges, mesh, traversal, layout, padding).
-/

@[expose] public section
namespace ConvexUnfolding.SectionG.HullScan

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionF.SignedRationalField
open ConvexUnfolding.SectionF.SupportingPlaneProgram
open ConvexUnfolding.SectionG.HullIndexing
open ConvexUnfolding.SectionG.HullScanTools
open ConvexUnfolding.SectionG.HullConditions
open ConvexUnfolding.BinaryTarget (FacetLabel FaceCode pointAt supporting exactlyThreeZeros
  fullDimension hullFacets containsVertex points faceLabels)

/-! ### Face records -/

def recA (r : Complexity.Word) := firstWord r
def recB (r : Complexity.Word) := firstWord (secondWord r)
def recC (r : Complexity.Word) := firstWord (secondWord (secondWord r))
def recArea (r : Complexity.Word) := secondWord (secondWord (secondWord r))

/-- The face record format. -/
def faceRecord (a b c area : Complexity.Word) : Complexity.Word :=
  pairWords a (pairWords b (pairWords c area))

@[simp] theorem recA_record (a b c area : Complexity.Word) : recA (faceRecord a b c area)=a := by
  simp [recA,faceRecord]
@[simp] theorem recB_record (a b c area : Complexity.Word) : recB (faceRecord a b c area)=b := by
  simp [recB,faceRecord]
@[simp] theorem recC_record (a b c area : Complexity.Word) : recC (faceRecord a b c area)=c := by
  simp [recC,faceRecord]
@[simp] theorem recArea_record (a b c area : Complexity.Word) :
    recArea (faceRecord a b c area)=area := by
  simp [recArea,faceRecord]

theorem recA_polyTime : PolyTime recA := firstWord_polyTime
theorem recB_polyTime : PolyTime recB := firstWord_polyTime.comp secondWord_polyTime
theorem recC_polyTime : PolyTime recC :=
  polyTime_comp (g:=fun v => firstWord (secondWord v)) (firstWord_polyTime.comp secondWord_polyTime)
    secondWord_polyTime
theorem recArea_polyTime : PolyTime recArea :=
  polyTime_comp (g:=fun v => secondWord (secondWord v)) (secondWord_polyTime.comp secondWord_polyTime)
    secondWord_polyTime

/-- A record represents a label triple. -/
def RepresentsLabel (r : Complexity.Word) (f : FacetLabel) : Prop :=
  value (recA r)=f.a ∧ value (recB r)=f.b ∧ value (recC r)=f.c

/-- A record represents a parsed face (labels and the rational area). -/
def RepresentsFace (r : Complexity.Word) (f : FaceCode) : Prop :=
  RepresentsLabel r f.label ∧ Represents (recArea r) f.area.value

abbrev LabelList := RepList RepresentsLabel
abbrev FaceList := RepList RepresentsFace

theorem faceList_labels {rs : List Complexity.Word} {fcs : List FaceCode}
    (h : FaceList rs fcs) : LabelList rs (fcs.map FaceCode.label) := by
  induction h with
  | nil => exact RepList.nil
  | cons hf _ ih => exact RepList.cons hf.1 ih

theorem pointList_repList {ws : List Complexity.Word} {vs : List Q3} (h : PointList ws vs) :
    RepList RepresentsPoint ws vs := by
  induction h with
  | nil => exact RepList.nil
  | cons hp _ ih => exact RepList.cons hp ih

theorem RepList.all_eq {α : Type} {Rep : Complexity.Word → α → Prop} {ws : List Complexity.Word}
    {as : List α} (h : RepList Rep ws as) (P : Complexity.Word → Bool) (Q : α → Bool)
    (hPQ : ∀w a, Rep w a → P w=Q a) : ws.all P=as.all Q := by
  induction h with
  | nil => rfl
  | cons hp _ ih => rw [List.all_cons,List.all_cons,ih,hPQ _ _ hp]

theorem RepList.any_eq {α : Type} {Rep : Complexity.Word → α → Prop} {ws : List Complexity.Word}
    {as : List α} (h : RepList Rep ws as) (P : Complexity.Word → Bool) (Q : α → Bool)
    (hPQ : ∀w a, Rep w a → P w=Q a) : ws.any P=as.any Q := by
  induction h with
  | nil => rfl
  | cons hp _ ih => rw [List.any_cons,List.any_cons,ih,hPQ _ _ hp]

theorem getD_drop (l : List Complexity.Word) (k m : Nat) :
    (l.drop k).getD m []=l.getD (k+m) [] := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_drop]

theorem encodeList_ne_nil_iff (l : List Complexity.Word) : encodeList l≠[] ↔ l≠[] := by
  cases l with
  | nil => simp [encodeList]
  | cons x xs => simp [encodeList,pairWords_ne_nil]

/-! ### Rational and point equality -/

def cmpW (f g : Complexity.Word → Complexity.Word) (w : Complexity.Word) : Complexity.Word :=
  SignedRationalComparison.comparisonWord (pairWith f g w)

theorem cmpW_polyTime (f g : Complexity.Word → Complexity.Word) (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (cmpW f g) :=
  polyTime_comp (g:=SignedRationalComparison.comparisonWord)
    SignedRationalComparison.comparisonWord_polyTime (pairWith_polyTime f g hf hg)

def eqRatW (f g : Complexity.Word → Complexity.Word) : Complexity.Word → Complexity.Word :=
  combine (fun a b => !a && !b) (cmpW f g) (cmpW g f)

theorem eqRatW_polyTime (f g : Complexity.Word → Complexity.Word) (hf : PolyTime f)
    (hg : PolyTime g) : PolyTime (eqRatW f g) :=
  combine_polyTime _ _ _ (cmpW_polyTime f g hf hg) (cmpW_polyTime g f hg hf)

theorem rat_eq_bit (p q : Rat) : (!decide (p<q) && !decide (q<p))=decide (p=q) := by
  by_cases h : p=q
  · subst h; simp [Rat.lt_irrefl]
  · rcases Rat.le_total (a:=p) (b:=q) with hl | hl
    · have h1 : p<q := Rat.lt_of_le_of_ne hl h
      simp [h1,h]
    · have h1 : q<p := Rat.lt_of_le_of_ne hl (Ne.symm h)
      simp [h1,h]

theorem eqRatW_spec {f g : Complexity.Word → Complexity.Word} {w : Complexity.Word} {p q : Rat}
    (hf : Represents (f w) p) (hg : Represents (g w) q) : eqRatW f g w=[decide (p=q)] := by
  rw [eqRatW,combine_spec,cmpW,cmpW,pairWith,pairWith,Represents.less hf hg,Represents.less hg hf]
  exact congrArg (fun b => [b]) (rat_eq_bit p q)

/-- On `pairWords p q`: the bit `[p ≠ q]` for represented points. -/
def pointNeW : Complexity.Word → Complexity.Word :=
  combine (fun a b => !(a && b)) (eqRatW (px firstWord) (px secondWord))
    (combine (· && ·) (eqRatW (py firstWord) (py secondWord)) (eqRatW (pz firstWord) (pz secondWord)))

theorem pointNeW_polyTime : PolyTime pointNeW :=
  combine_polyTime _ _ _
    (eqRatW_polyTime _ _ (px_polyTime _ firstWord_polyTime) (px_polyTime _ secondWord_polyTime))
    (combine_polyTime _ _ _
      (eqRatW_polyTime _ _ (py_polyTime _ firstWord_polyTime) (py_polyTime _ secondWord_polyTime))
      (eqRatW_polyTime _ _ (pz_polyTime _ firstWord_polyTime) (pz_polyTime _ secondWord_polyTime)))

theorem q3_eq_iff (P Q : Q3) : P=Q ↔ P.x=Q.x ∧ P.y=Q.y ∧ P.z=Q.z := by
  cases P; cases Q; simp

theorem pointNeW_spec {p q : Complexity.Word} {P Q : Q3} (hp : RepresentsPoint p P)
    (hq : RepresentsPoint q Q) : pointNeW (pairWords p q)=[decide (P≠Q)] := by
  have ex := eqRatW_spec (f:=px firstWord) (g:=px secondWord) (w:=pairWords p q)
    (by simpa [px] using hp.1) (by simpa [px] using hq.1)
  have ey := eqRatW_spec (f:=py firstWord) (g:=py secondWord) (w:=pairWords p q)
    (by simpa [py] using hp.2.1) (by simpa [py] using hq.2.1)
  have ez := eqRatW_spec (f:=pz firstWord) (g:=pz secondWord) (w:=pairWords p q)
    (by simpa [pz] using hp.2.2) (by simpa [pz] using hq.2.2)
  rw [pointNeW,combine_spec,combine_spec,ex,ey,ez]
  simp only [List.headD_cons]
  apply congrArg (fun b => [b])
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff,ne_eq,q3_eq_iff]
  by_cases h1 : P.x=Q.x <;> by_cases h2 : P.y=Q.y <;> by_cases h3 : P.z=Q.z <;> simp [h1,h2,h3]

/-! ### Piece 1: at least four vertices -/

def lenFourW (w : Complexity.Word) : Complexity.Word :=
  nonemptyWord (dropWord (pairWith firstWord (constWord (unary 3)) w))

theorem lenFourW_polyTime : PolyTime lenFourW :=
  polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime
    (polyTime_comp (g:=dropWord) dropWord_polyTime
      (pairWith_polyTime _ _ firstWord_polyTime (constWord_polyTime _)))

theorem lenFourW_spec (ws : List Complexity.Word) (R : Complexity.Word) :
    lenFourW (pairWords (encodeList ws) R)=[decide (4≤ws.length)] := by
  simp only [lenFourW,pairWith,firstWord_pair,constWord,dropWord_spec,unary_length,nonemptyWord_spec]
  congr 2
  apply propext
  rw [encodeList_ne_nil_iff]
  cases h : ws.drop 3 with
  | nil =>
    have := congrArg List.length h
    simp only [List.length_drop,List.length_nil] at this
    simp only [ne_eq,not_true_eq_false,false_iff]
    omega
  | cons x xs =>
    have := congrArg List.length h
    simp only [List.length_drop,List.length_cons] at this
    simp only [ne_eq,reduceCtorEq,not_false_eq_true,true_iff]
    omega

/-! ### Piece 2: distinct vertices -/

def nodupW (w : Complexity.Word) : Complexity.Word := pairwiseWord pointNeW (firstWord w)

theorem nodupW_polyTime : PolyTime nodupW :=
  polyTime_comp (g:=pairwiseWord pointNeW) (pairwiseWord_polyTime _ pointNeW_polyTime)
    firstWord_polyTime

theorem nodupW_spec {ws : List Complexity.Word} {vs : List Q3} (hvs : PointList ws vs)
    (R : Complexity.Word) :
    (nodupW (pairWords (encodeList ws) R)).headD false=true ↔ vs.Nodup := by
  rw [nodupW,firstWord_pair,pairwiseWord_spec]
  apply (pointList_repList hvs).pairwise_iff
  intro w a w' a' hw hw'
  rw [pointNeW_spec hw hw']
  simp

/-! ### Piece 3: `fullDimension` -/

def dimO (w : Complexity.Word) := firstWord (firstWord w)
def dimP1 (w : Complexity.Word) := firstWord (secondWord (firstWord w))
def dimRest (w : Complexity.Word) := secondWord (secondWord (firstWord w))
def dimU : Complexity.Word → Complexity.Word := vsub dimP1 dimO

/-- Context `pairWords o u`, element `p`: the cross product `u × (p - o)`. -/
def dimCross : Complexity.Word → Complexity.Word :=
  vcross (fun v => secondWord (firstWord v)) (vsub secondWord (fun v => firstWord (firstWord v)))
def dimFindTest : Complexity.Word → Complexity.Word := nonzero (vdot dimCross dimCross)
def dimFind (w : Complexity.Word) : Complexity.Word :=
  findWith dimFindTest (pairWith (pairWith dimO dimU) dimRest w)
def dimFlag (w : Complexity.Word) := firstWord (dimFind w)
def dimV (w : Complexity.Word) := secondWord (dimFind w)
def dimNormal : Complexity.Word → Complexity.Word := vcross dimU (vsub dimV dimO)
/-- Context `pairWords o normal`, element `p`: `normal · (p - o) ≠ 0`. -/
def dimAnyTest : Complexity.Word → Complexity.Word :=
  nonzero (vdot (fun v => secondWord (firstWord v)) (vsub secondWord (fun v => firstWord (firstWord v))))
def dimAny (w : Complexity.Word) : Complexity.Word :=
  anyWith dimAnyTest (pairWith (pairWith dimO dimNormal) firstWord w)
def fullDimW : Complexity.Word → Complexity.Word := combine (· && ·) dimFlag dimAny

theorem fullDimW_polyTime : PolyTime fullDimW := by
  have hO : PolyTime dimO := firstWord_polyTime.comp firstWord_polyTime
  have hP1 : PolyTime dimP1 :=
    polyTime_comp (g:=fun v => firstWord (secondWord v)) (firstWord_polyTime.comp secondWord_polyTime)
      firstWord_polyTime
  have hRest : PolyTime dimRest :=
    polyTime_comp (g:=fun v => secondWord (secondWord v)) (secondWord_polyTime.comp secondWord_polyTime)
      firstWord_polyTime
  have hU : PolyTime dimU := vsub_polyTime _ _ hP1 hO
  have hc1 : PolyTime (fun v => secondWord (firstWord v)) := secondWord_polyTime.comp firstWord_polyTime
  have hc0 : PolyTime (fun v => firstWord (firstWord v)) := firstWord_polyTime.comp firstWord_polyTime
  have hCross : PolyTime dimCross := vcross_polyTime _ _ hc1 (vsub_polyTime _ _ secondWord_polyTime hc0)
  have hFT : PolyTime dimFindTest := nonzero_polyTime _ (vdot_polyTime _ _ hCross hCross)
  have hFind : PolyTime dimFind :=
    polyTime_comp (g:=findWith dimFindTest) (findWith_polyTime _ hFT)
      (pairWith_polyTime _ _ (pairWith_polyTime _ _ hO hU) hRest)
  have hFlag : PolyTime dimFlag := polyTime_comp (g:=firstWord) firstWord_polyTime hFind
  have hV : PolyTime dimV := polyTime_comp (g:=secondWord) secondWord_polyTime hFind
  have hN : PolyTime dimNormal := vcross_polyTime _ _ hU (vsub_polyTime _ _ hV hO)
  have hAT : PolyTime dimAnyTest :=
    nonzero_polyTime _ (vdot_polyTime _ _ hc1 (vsub_polyTime _ _ secondWord_polyTime hc0))
  have hAny : PolyTime dimAny :=
    polyTime_comp (g:=anyWith dimAnyTest) (anyWith_polyTime _ hAT)
      (pairWith_polyTime _ _ (pairWith_polyTime _ _ hO hN) firstWord_polyTime)
  exact combine_polyTime _ _ _ hFlag hAny

theorem fullDimension_cons2 (v0 v1 : Q3) (vrest : List Q3) :
    fullDimension (v0::v1::vrest)=
      match vrest.find? (fun p => decide (sq3 (cross3 (sub3 v1 v0) (sub3 p v0))≠0)) with
      | none => false
      | some v => (v0::v1::vrest).any
          (fun p => decide (dot3 (cross3 (sub3 v1 v0) (sub3 v v0)) (sub3 p v0)≠0)) := rfl

theorem fullDimW_spec {ws : List Complexity.Word} {vs : List Q3} (hvs : PointList ws vs)
    (hlen : 2≤vs.length) (R : Complexity.Word) :
    (fullDimW (pairWords (encodeList ws) R)).headD false=fullDimension vs := by
  cases hvs with
  | nil => simp at hlen
  | @cons w0 ws1 v0 vs1 h0 hvs1 =>
  cases hvs1 with
  | nil => simp at hlen
  | @cons w1 rest v1 vrest h1 hrest =>
  rw [fullDimension_cons2]
  have eO : dimO (pairWords (encodeList (w0::w1::rest)) R)=w0 := by simp [dimO,encodeList]
  have eP1 : dimP1 (pairWords (encodeList (w0::w1::rest)) R)=w1 := by simp [dimP1,encodeList]
  have eRest : dimRest (pairWords (encodeList (w0::w1::rest)) R)=encodeList rest := by
    simp [dimRest,encodeList]
  have hU : RepresentsPoint (dimU (pairWords (encodeList (w0::w1::rest)) R)) (sub3 v1 v0) :=
    vsub_represents (by rw [eP1]; exact h1) (by rw [eO]; exact h0)
  generalize hW : pairWords (encodeList (w0::w1::rest)) R=W at eO eP1 eRest hU
  generalize huW : dimU W=uW at hU
  -- the search predicate
  have hpred : ∀x p, RepresentsPoint x p →
      (dimFindTest (pairWords (pairWords w0 uW) x)).headD false=
        decide (sq3 (cross3 (sub3 v1 v0) (sub3 p v0))≠0) := by
    intro x p hx
    have hc : RepresentsPoint (dimCross (pairWords (pairWords w0 uW) x))
        (cross3 (sub3 v1 v0) (sub3 p v0)) :=
      vcross_represents (by simpa using hU) (vsub_represents (by simpa using hx) (by simpa using h0))
    rw [dimFindTest,nonzero_spec (vdot_represents hc hc)]
    rfl
  have hfind : dimFind W=findResult (fun x => (dimFindTest (pairWords (pairWords w0 uW) x)).headD false)
      [] rest := by
    rw [dimFind,pairWith,pairWith,eO,huW,eRest,findWith_spec]
  have hrel := (pointList_repList hrest).find_rel
    (fun x => (dimFindTest (pairWords (pairWords w0 uW) x)).headD false)
    (fun p => decide (sq3 (cross3 (sub3 v1 v0) (sub3 p v0))≠0)) hpred
  have hall : RepList RepresentsPoint (w0::w1::rest) (v0::v1::vrest) :=
    RepList.cons h0 (RepList.cons h1 (pointList_repList hrest))
  have eAll : firstWord W=encodeList (w0::w1::rest) := by rw [←hW,firstWord_pair]
  cases hA : rest.find? (fun x => (dimFindTest (pairWords (pairWords w0 uW) x)).headD false) with
  | none =>
    cases hB : vrest.find? (fun p => decide (sq3 (cross3 (sub3 v1 v0) (sub3 p v0))≠0)) with
    | none =>
      simp only [fullDimW,combine_spec,dimFlag,hfind,findResult,hA,firstWord_pair,List.headD_cons,
        Bool.false_and]
    | some v => rw [hA,hB] at hrel; simp [FindRel] at hrel
  | some x =>
    cases hB : vrest.find? (fun p => decide (sq3 (cross3 (sub3 v1 v0) (sub3 p v0))≠0)) with
    | none => rw [hA,hB] at hrel; simp [FindRel] at hrel
    | some v =>
      rw [hA,hB] at hrel
      simp only [FindRel] at hrel
      have eV : dimV W=x := by
        rw [dimV,hfind,findResult,hA,secondWord_pair]
      have hN : RepresentsPoint (dimNormal W) (cross3 (sub3 v1 v0) (sub3 v v0)) :=
        vcross_represents (by rw [huW]; exact hU) (vsub_represents (by rw [eV]; exact hrel)
          (by rw [eO]; exact h0))
      have hany : (dimAny W).headD false=(v0::v1::vrest).any
          (fun p => decide (dot3 (cross3 (sub3 v1 v0) (sub3 v v0)) (sub3 p v0)≠0)) := by
        rw [dimAny,pairWith,pairWith,eO,eAll,anyWith_spec,List.headD_cons]
        apply RepList.any_eq hall
        intro y p hy
        rw [dimAnyTest,nonzero_spec (vdot_represents (by simpa using hN)
          (vsub_represents (by simpa using hy) (by simpa using h0)))]
        rfl
      simp only [fullDimW,combine_spec,dimFlag,hfind,findResult,hA,firstWord_pair,List.headD_cons,
        Bool.true_and]
      exact hany

/-! ### Piece 4: per-face bounds, `supporting` and `exactlyThreeZeros` -/

def lbV (v : Complexity.Word) := firstWord v
def lbA (v : Complexity.Word) := recA (secondWord v)
def lbB (v : Complexity.Word) := recB (secondWord v)
def lbC (v : Complexity.Word) := recC (secondWord v)
def lbN (v : Complexity.Word) := binOf (lenWord (firstWord v))
def lbBounds : Complexity.Word → Complexity.Word :=
  combine (· && ·) (lessOf lbA lbB) (combine (· && ·) (lessOf lbB lbC) (lessOf lbC lbN))
def lbPa (v : Complexity.Word) := lookupWord (pairWith lbA lbV v)
def lbPb (v : Complexity.Word) := lookupWord (pairWith lbB lbV v)
def lbPc (v : Complexity.Word) := lookupWord (pairWith lbC lbV v)
def lbTriple : Complexity.Word → Complexity.Word := pairWith lbPa (pairWith lbPb lbPc)
def lbSupp (v : Complexity.Word) := supportingWord (pairWith lbTriple lbV v)
/-- Context the triple, element a vertex: the bit `[signed plane value = 0]`. -/
def zeroTest : Complexity.Word → Complexity.Word :=
  combine (fun a _ => !a) (nonzero signW) (nonzero signW)
def lbZeros (v : Complexity.Word) := lengthThree (countWith zeroTest (pairWith lbTriple lbV v))
def labTest : Complexity.Word → Complexity.Word :=
  combine (· && ·) lbBounds (combine (· && ·) lbSupp lbZeros)
def labelsW : Complexity.Word → Complexity.Word := allWith labTest

theorem labelsW_polyTime : PolyTime labelsW := by
  have hV : PolyTime lbV := firstWord_polyTime
  have hA : PolyTime lbA := polyTime_comp (g:=recA) recA_polyTime secondWord_polyTime
  have hB : PolyTime lbB := polyTime_comp (g:=recB) recB_polyTime secondWord_polyTime
  have hC : PolyTime lbC := polyTime_comp (g:=recC) recC_polyTime secondWord_polyTime
  have hN : PolyTime lbN := polyTime_comp (g:=binOf) binOf_polyTime
    (polyTime_comp (g:=lenWord) lenWord_polyTime firstWord_polyTime)
  have hBd : PolyTime lbBounds :=
    combine_polyTime _ _ _ (lessOf_polyTime _ _ hA hB)
      (combine_polyTime _ _ _ (lessOf_polyTime _ _ hB hC) (lessOf_polyTime _ _ hC hN))
  have hPa : PolyTime lbPa := polyTime_comp (g:=lookupWord) lookupWord_polyTime (pairWith_polyTime _ _ hA hV)
  have hPb : PolyTime lbPb := polyTime_comp (g:=lookupWord) lookupWord_polyTime (pairWith_polyTime _ _ hB hV)
  have hPc : PolyTime lbPc := polyTime_comp (g:=lookupWord) lookupWord_polyTime (pairWith_polyTime _ _ hC hV)
  have hT : PolyTime lbTriple := pairWith_polyTime _ _ hPa (pairWith_polyTime _ _ hPb hPc)
  have hS : PolyTime lbSupp := polyTime_comp (g:=supportingWord) supportingWord_polyTime
    (pairWith_polyTime _ _ hT hV)
  have hZT : PolyTime zeroTest := combine_polyTime _ _ _ (nonzero_polyTime _ signW_polyTime)
    (nonzero_polyTime _ signW_polyTime)
  have hZ : PolyTime lbZeros := polyTime_comp (g:=lengthThree) lengthThree_polyTime
    (polyTime_comp (g:=countWith zeroTest) (countWith_polyTime _ hZT) (pairWith_polyTime _ _ hT hV))
  exact allWith_polyTime _ (combine_polyTime _ _ _ hBd (combine_polyTime _ _ _ hS hZ))

theorem not_ne_bit (q : Rat) : (!decide (q≠0))=decide (q=0) := by
  by_cases h : q=0 <;> simp [h]

theorem labTest_spec {ws : List Complexity.Word} {vs : List Q3} (hvs : PointList ws vs)
    {r : Complexity.Word} {f : FacetLabel} (hr : RepresentsLabel r f) :
    (labTest (pairWords (encodeList ws) r)).headD false=true ↔
      f.a<f.b ∧ f.b<f.c ∧ f.c<vs.length ∧ supporting vs f=true ∧ exactlyThreeZeros vs f=true := by
  have hlen := pointList_length hvs
  obtain ⟨ha,hb,hc⟩ := hr
  have eA : lbA (pairWords (encodeList ws) r)=recA r := by simp [lbA]
  have eB : lbB (pairWords (encodeList ws) r)=recB r := by simp [lbB]
  have eC : lbC (pairWords (encodeList ws) r)=recC r := by simp [lbC]
  have eV : lbV (pairWords (encodeList ws) r)=encodeList ws := by simp [lbV]
  have eN : value (lbN (pairWords (encodeList ws) r))=vs.length := by
    simp [lbN,lenWord_spec,binOf_value,hlen]
  have hbd : (lbBounds (pairWords (encodeList ws) r)).headD false=
      (decide (f.a<f.b) && (decide (f.b<f.c) && decide (f.c<vs.length))) := by
    simp only [lbBounds,combine_spec,lessOf_spec,eA,eB,eC,eN,ha,hb,hc,List.headD_cons]
  rw [labTest,combine_spec,combine_spec,hbd]
  simp only [List.headD_cons,Bool.and_eq_true,decide_eq_true_eq]
  generalize hW : pairWords (encodeList ws) r=W at eA eB eC eV eN
  by_cases hB : f.a<f.b ∧ f.b<f.c ∧ f.c<vs.length
  · obtain ⟨h1,h2,h3⟩ := hB
    have hPa : RepresentsPoint (lbPa W) (pointAt vs f.a) := by
      simp only [lbPa,pairWith,eA,eV]; rw [←ha]; exact lookupWord_point ws vs hvs _ (by omega)
    have hPb : RepresentsPoint (lbPb W) (pointAt vs f.b) := by
      simp only [lbPb,pairWith,eB,eV]; rw [←hb]; exact lookupWord_point ws vs hvs _ (by omega)
    have hPc : RepresentsPoint (lbPc W) (pointAt vs f.c) := by
      simp only [lbPc,pairWith,eC,eV]; rw [←hc]; exact lookupWord_point ws vs hvs _ (by omega)
    have eT : lbTriple W=pairWords (lbPa W) (pairWords (lbPb W) (lbPc W)) := rfl
    have hS : (lbSupp W).headD false=supporting vs f := by
      rw [lbSupp,pairWith,eT,eV,supportingWord_target vs f _ _ _ ws hPa hPb hPc hvs]
      rfl
    have hPQ : ∀x p, RepresentsPoint x p →
        (zeroTest (pairWords (pairWords (lbPa W) (pairWords (lbPb W) (lbPc W))) x)).headD false=
          ((fun s => decide (s=0)) ∘
            (fun p => dot3 (BinaryTarget.normal vs f) (sub3 p (pointAt vs f.a)))) p := by
      intro x p hx
      rw [zeroTest,combine_spec,nonzero_spec (signW_represents _ _ _ _ _ _ _ _ hPa hPb hPc hx)]
      exact not_ne_bit _
    have hZ : (lbZeros W).headD false=exactlyThreeZeros vs f := by
      rw [lbZeros,pairWith,eT,eV,countWith_spec,lengthThree_spec,unary_length,List.headD_cons,
        (pointList_repList hvs).countP_eq _ _ hPQ]
      unfold exactlyThreeZeros BinaryTarget.signs
      rw [←List.countP_eq_length_filter,List.countP_map]
    rw [hS,hZ]
    simp [h1,h2,h3]
  · constructor
    · rintro ⟨hbd,_⟩
      exact absurd hbd hB
    · rintro ⟨h1,h2,h3,_⟩
      exact absurd ⟨h1,h2,h3⟩ hB

theorem labelsW_spec {ws : List Complexity.Word} {vs : List Q3} (hvs : PointList ws vs)
    {rs : List Complexity.Word} {L : List FacetLabel} (hL : LabelList rs L) :
    (labelsW (pairWords (encodeList ws) (encodeList rs))).headD false=true ↔
      ∀f, f∈L → f.a<f.b ∧ f.b<f.c ∧ f.c<vs.length ∧ supporting vs f=true ∧
        exactlyThreeZeros vs f=true := by
  rw [labelsW,allWith_spec,List.headD_cons,List.all_eq_true]
  exact hL.all_iff _ _ (fun r f hr => labTest_spec hvs hr)

/-! ### Piece 5: vertex coverage -/

/-- Context a binary index, element a record: the index is one of its labels. -/
def covInner : Complexity.Word → Complexity.Word :=
  combine (· || ·) (eqNatW firstWord (fun v => recA (secondWord v)))
    (combine (· || ·) (eqNatW firstWord (fun v => recB (secondWord v)))
      (eqNatW firstWord (fun v => recC (secondWord v))))
/-- Context the record list, element `(unary i, vertex)`. -/
def covTest (v : Complexity.Word) : Complexity.Word :=
  anyWith covInner (pairWith (fun v => binOf (firstWord (secondWord v))) firstWord v)
def coverW (w : Complexity.Word) : Complexity.Word :=
  allIdx covTest (pairWith (pairWith secondWord (constWord [])) firstWord w)

theorem coverW_polyTime : PolyTime coverW := by
  have hI : PolyTime covInner :=
    combine_polyTime _ _ _ (eqNatW_polyTime _ _ firstWord_polyTime
        (polyTime_comp (g:=recA) recA_polyTime secondWord_polyTime))
      (combine_polyTime _ _ _ (eqNatW_polyTime _ _ firstWord_polyTime
          (polyTime_comp (g:=recB) recB_polyTime secondWord_polyTime))
        (eqNatW_polyTime _ _ firstWord_polyTime
          (polyTime_comp (g:=recC) recC_polyTime secondWord_polyTime)))
  have hT : PolyTime covTest :=
    polyTime_comp (g:=anyWith covInner) (anyWith_polyTime _ hI)
      (pairWith_polyTime _ _ (polyTime_comp (g:=binOf) binOf_polyTime
        (firstWord_polyTime.comp secondWord_polyTime)) firstWord_polyTime)
  exact polyTime_comp (g:=allIdx covTest) (allIdx_polyTime _ hT)
    (pairWith_polyTime _ _ (pairWith_polyTime _ _ secondWord_polyTime (constWord_polyTime _))
      firstWord_polyTime)

theorem covInner_spec {r : Complexity.Word} {f : FacetLabel} (hr : RepresentsLabel r f) (i : Nat)
    (b : Complexity.Word) (hb : value b=i) :
    (covInner (pairWords b r)).headD false=containsVertex f i := by
  obtain ⟨h1,h2,h3⟩ := hr
  simp only [covInner,combine_spec,eqNatW_spec,firstWord_pair,secondWord_pair,h1,h2,h3,hb,
    List.headD_cons,containsVertex]
  by_cases e1 : i=f.a <;> by_cases e2 : i=f.b <;> by_cases e3 : i=f.c <;> simp [e1,e2,e3]

theorem coverW_spec (ws : List Complexity.Word) {rs : List Complexity.Word} {L : List FacetLabel}
    (hL : LabelList rs L) :
    (coverW (pairWords (encodeList ws) (encodeList rs))).headD false=true ↔
      ∀i, i<ws.length → ∃f, f∈L ∧ containsVertex f i=true := by
  have h0 : ([] : Complexity.Word)=unary 0 := rfl
  simp only [coverW,pairWith,secondWord_pair,firstWord_pair,constWord]
  rw [h0,allIdx_spec]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro _
  simp only [covTest,pairWith,firstWord_pair,secondWord_pair,anyWith_spec,List.headD_cons,
    List.any_eq_true]
  exact hL.any_iff _ _ (fun r f hr => by rw [covInner_spec hr i _ (by simp)])

/-! ### Piece 6: strictly increasing face labels -/

def lexW : Complexity.Word → Complexity.Word :=
  combine (· || ·) (lessOf (fun v => recA (firstWord v)) (fun v => recA (secondWord v)))
    (combine (· && ·) (eqNatW (fun v => recA (firstWord v)) (fun v => recA (secondWord v)))
      (combine (· || ·) (lessOf (fun v => recB (firstWord v)) (fun v => recB (secondWord v)))
        (combine (· && ·) (eqNatW (fun v => recB (firstWord v)) (fun v => recB (secondWord v)))
          (lessOf (fun v => recC (firstWord v)) (fun v => recC (secondWord v))))))

theorem lexW_polyTime : PolyTime lexW := by
  have a1 : PolyTime (fun v => recA (firstWord v)) := polyTime_comp (g:=recA) recA_polyTime firstWord_polyTime
  have a2 : PolyTime (fun v => recA (secondWord v)) := polyTime_comp (g:=recA) recA_polyTime secondWord_polyTime
  have b1 : PolyTime (fun v => recB (firstWord v)) := polyTime_comp (g:=recB) recB_polyTime firstWord_polyTime
  have b2 : PolyTime (fun v => recB (secondWord v)) := polyTime_comp (g:=recB) recB_polyTime secondWord_polyTime
  have c1 : PolyTime (fun v => recC (firstWord v)) := polyTime_comp (g:=recC) recC_polyTime firstWord_polyTime
  have c2 : PolyTime (fun v => recC (secondWord v)) := polyTime_comp (g:=recC) recC_polyTime secondWord_polyTime
  exact combine_polyTime _ _ _ (lessOf_polyTime _ _ a1 a2)
    (combine_polyTime _ _ _ (eqNatW_polyTime _ _ a1 a2)
      (combine_polyTime _ _ _ (lessOf_polyTime _ _ b1 b2)
        (combine_polyTime _ _ _ (eqNatW_polyTime _ _ b1 b2) (lessOf_polyTime _ _ c1 c2))))

theorem lexW_spec {r s : Complexity.Word} {f g : FacetLabel} (hr : RepresentsLabel r f)
    (hs : RepresentsLabel s g) : (lexW (pairWords r s)).headD false=true ↔ lexLt f g := by
  obtain ⟨r1,r2,r3⟩ := hr
  obtain ⟨s1,s2,s3⟩ := hs
  simp only [lexW,combine_spec,lessOf_spec,eqNatW_spec,firstWord_pair,secondWord_pair,
    r1,r2,r3,s1,s2,s3,List.headD_cons,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,lexLt]

def sortedW (w : Complexity.Word) : Complexity.Word := pairwiseWord lexW (secondWord w)

theorem sortedW_polyTime : PolyTime sortedW :=
  polyTime_comp (g:=pairwiseWord lexW) (pairwiseWord_polyTime _ lexW_polyTime) secondWord_polyTime

theorem sortedW_spec (V : Complexity.Word) {rs : List Complexity.Word} {L : List FacetLabel}
    (hL : LabelList rs L) :
    (sortedW (pairWords V (encodeList rs))).headD false=true ↔ L.Pairwise lexLt := by
  rw [sortedW,secondWord_pair,pairwiseWord_spec]
  exact hL.pairwise_iff _ _ (fun r f s g hr hs => lexW_spec hr hs)

/-! ### Piece 7: every supporting candidate is listed -/

/-- Successor of a unary counter field. -/
def succW (f : Complexity.Word → Complexity.Word) (v : Complexity.Word) : Complexity.Word :=
  appendWord (pairWith f (constWord [true]) v)

theorem succW_polyTime (f : Complexity.Word → Complexity.Word) (hf : PolyTime f) :
    PolyTime (succW f) :=
  polyTime_comp (g:=appendWord) appendWord_polyTime (pairWith_polyTime _ _ hf (constWord_polyTime _))

def cmUi (v : Complexity.Word) := firstWord (secondWord (firstWord (firstWord v)))
def cmXi (v : Complexity.Word) := secondWord (secondWord (firstWord (firstWord v)))
def cmUj (v : Complexity.Word) := firstWord (secondWord (firstWord v))
def cmXj (v : Complexity.Word) := secondWord (secondWord (firstWord v))
def cmUk (v : Complexity.Word) := firstWord (secondWord v)
def cmXk (v : Complexity.Word) := secondWord (secondWord v)
def cmV (v : Complexity.Word) := firstWord (firstWord (firstWord (firstWord v)))
def cmR (v : Complexity.Word) := secondWord (firstWord (firstWord (firstWord v)))

/-- Context `pairWords bi (pairWords bj bk)`, element a record: equal labels. -/
def memTest : Complexity.Word → Complexity.Word :=
  combine (· && ·) (eqNatW (fun v => firstWord (firstWord v)) (fun v => recA (secondWord v)))
    (combine (· && ·)
      (eqNatW (fun v => firstWord (secondWord (firstWord v))) (fun v => recB (secondWord v)))
      (eqNatW (fun v => secondWord (secondWord (firstWord v))) (fun v => recC (secondWord v))))
def cmSupp (v : Complexity.Word) : Complexity.Word :=
  supportingWord (pairWith (pairWith cmXi (pairWith cmXj cmXk)) cmV v)
def cmMem (v : Complexity.Word) : Complexity.Word :=
  anyWith memTest (pairWith (pairWith (fun v => binOf (cmUi v))
    (pairWith (fun v => binOf (cmUj v)) (fun v => binOf (cmUk v)))) cmR v)
/-- Innermost test on `(((W,(i,xi)),(j,xj)),(k,xk))`: supporting implies listed. -/
def completeInner : Complexity.Word → Complexity.Word := combine (fun s m => !s || m) cmSupp cmMem
/-- Middle scan on `((W,(i,xi)),(j,xj))` over the vertices after `j`. -/
def completeMiddle (v : Complexity.Word) : Complexity.Word :=
  allIdx completeInner (pairWith (pairWith (fun v => v) (succW (fun v => firstWord (secondWord v))))
    (fun v => dropWord (pairWith (fun v => firstWord (firstWord (firstWord v)))
      (succW (fun v => firstWord (secondWord v))) v)) v)
/-- Outer scan on `(W,(i,xi))` over the vertices after `i`. -/
def completeOuter (v : Complexity.Word) : Complexity.Word :=
  allIdx completeMiddle (pairWith (pairWith (fun v => v) (succW (fun v => firstWord (secondWord v))))
    (fun v => dropWord (pairWith (fun v => firstWord (firstWord v))
      (succW (fun v => firstWord (secondWord v))) v)) v)
def completeW (w : Complexity.Word) : Complexity.Word :=
  allIdx completeOuter (pairWith (pairWith (fun w => w) (constWord [])) firstWord w)

theorem completeW_polyTime : PolyTime completeW := by
  have f := firstWord_polyTime
  have s := secondWord_polyTime
  have hUi : PolyTime cmUi := f.comp (s.comp (f.comp f))
  have hXi : PolyTime cmXi := s.comp (s.comp (f.comp f))
  have hUj : PolyTime cmUj := f.comp (s.comp f)
  have hXj : PolyTime cmXj := s.comp (s.comp f)
  have hUk : PolyTime cmUk := f.comp s
  have hXk : PolyTime cmXk := s.comp s
  have hV : PolyTime cmV := f.comp (f.comp (f.comp f))
  have hR : PolyTime cmR := s.comp (f.comp (f.comp f))
  have hM : PolyTime memTest :=
    combine_polyTime _ _ _ (eqNatW_polyTime _ _ (f.comp f) (polyTime_comp (g:=recA) recA_polyTime s))
      (combine_polyTime _ _ _
        (eqNatW_polyTime _ _ (f.comp (s.comp f)) (polyTime_comp (g:=recB) recB_polyTime s))
        (eqNatW_polyTime _ _ (s.comp (s.comp f)) (polyTime_comp (g:=recC) recC_polyTime s)))
  have hS : PolyTime cmSupp :=
    polyTime_comp (g:=supportingWord) supportingWord_polyTime
      (pairWith_polyTime _ _ (pairWith_polyTime _ _ hXi (pairWith_polyTime _ _ hXj hXk)) hV)
  have hMem : PolyTime cmMem :=
    polyTime_comp (g:=anyWith memTest) (anyWith_polyTime _ hM)
      (pairWith_polyTime _ _
        (pairWith_polyTime _ _ (polyTime_comp (g:=binOf) binOf_polyTime hUi)
          (pairWith_polyTime _ _ (polyTime_comp (g:=binOf) binOf_polyTime hUj)
            (polyTime_comp (g:=binOf) binOf_polyTime hUk))) hR)
  have hIn : PolyTime completeInner := combine_polyTime _ _ _ hS hMem
  have hMid : PolyTime completeMiddle :=
    polyTime_comp (g:=allIdx completeInner) (allIdx_polyTime _ hIn)
      (pairWith_polyTime _ _ (pairWith_polyTime _ _ polyTime_id (succW_polyTime _ (f.comp s)))
        (polyTime_comp (g:=dropWord) dropWord_polyTime
          (pairWith_polyTime _ _ (f.comp (f.comp f)) (succW_polyTime _ (f.comp s)))))
  have hOut : PolyTime completeOuter :=
    polyTime_comp (g:=allIdx completeMiddle) (allIdx_polyTime _ hMid)
      (pairWith_polyTime _ _ (pairWith_polyTime _ _ polyTime_id (succW_polyTime _ (f.comp s)))
        (polyTime_comp (g:=dropWord) dropWord_polyTime
          (pairWith_polyTime _ _ (f.comp f) (succW_polyTime _ (f.comp s)))))
  exact polyTime_comp (g:=allIdx completeOuter) (allIdx_polyTime _ hOut)
    (pairWith_polyTime _ _ (pairWith_polyTime _ _ polyTime_id (constWord_polyTime _)) f)

/-- The innermost test at three vertex indices. -/
def innerProp (ws rs : List Complexity.Word) (a b c : Nat) : Prop :=
  (completeInner (pairWords (pairWords (pairWords (pairWords (encodeList ws) (encodeList rs))
    (pairWords (unary a) (ws.getD a []))) (pairWords (unary b) (ws.getD b [])))
    (pairWords (unary c) (ws.getD c [])))).headD false=true

theorem memTest_spec {r : Complexity.Word} {f : FacetLabel} (hr : RepresentsLabel r f)
    {bi bj bk : Complexity.Word} {a b c : Nat} (hi : value bi=a) (hj : value bj=b) (hk : value bk=c) :
    (memTest (pairWords (pairWords bi (pairWords bj bk)) r)).headD false=true ↔
      f=(⟨a,b,c⟩ : FacetLabel) := by
  obtain ⟨h1,h2,h3⟩ := hr
  simp only [memTest,combine_spec,eqNatW_spec,firstWord_pair,secondWord_pair,h1,h2,h3,hi,hj,hk,
    List.headD_cons,Bool.and_eq_true,decide_eq_true_eq]
  cases f with
  | mk fa fb fc =>
    simp only [FacetLabel.mk.injEq]
    constructor
    · rintro ⟨e1,e2,e3⟩; exact ⟨e1.symm,e2.symm,e3.symm⟩
    · rintro ⟨e1,e2,e3⟩; exact ⟨e1.symm,e2.symm,e3.symm⟩

theorem innerProp_iff {ws : List Complexity.Word} {vs : List Q3} (hvs : PointList ws vs)
    {rs : List Complexity.Word} {L : List FacetLabel} (hL : LabelList rs L) (a b c : Nat)
    (ha : a<vs.length) (hb : b<vs.length) (hc : c<vs.length) :
    innerProp ws rs a b c ↔ (supporting vs ⟨a,b,c⟩=true → (⟨a,b,c⟩ : FacetLabel)∈L) := by
  have hS : cmSupp (pairWords (pairWords (pairWords (pairWords (encodeList ws) (encodeList rs))
      (pairWords (unary a) (ws.getD a []))) (pairWords (unary b) (ws.getD b [])))
      (pairWords (unary c) (ws.getD c [])))=[supporting vs ⟨a,b,c⟩] := by
    simp only [cmSupp,pairWith,cmXi,cmXj,cmXk,cmV,firstWord_pair,secondWord_pair]
    exact supportingWord_target vs ⟨a,b,c⟩ _ _ _ ws (pointList_getD hvs a ha)
      (pointList_getD hvs b hb) (pointList_getD hvs c hc) hvs
  have hM : (cmMem (pairWords (pairWords (pairWords (pairWords (encodeList ws) (encodeList rs))
      (pairWords (unary a) (ws.getD a []))) (pairWords (unary b) (ws.getD b [])))
      (pairWords (unary c) (ws.getD c [])))).headD false=true ↔ (⟨a,b,c⟩ : FacetLabel)∈L := by
    simp only [cmMem,pairWith,cmUi,cmUj,cmUk,cmR,firstWord_pair,secondWord_pair,anyWith_spec,
      List.headD_cons,List.any_eq_true]
    rw [hL.any_iff _ (fun f => f=(⟨a,b,c⟩ : FacetLabel))
      (fun r f hr => memTest_spec hr (by simp) (by simp) (by simp))]
    simp
  unfold innerProp
  rw [completeInner,combine_spec,hS,List.headD_cons,Bool.or_eq_true,Bool.not_eq_true',←hM]
  cases supporting vs ⟨a,b,c⟩ <;> simp

theorem completeMiddle_spec (ws rs : List Complexity.Word) (a b : Nat) :
    (completeMiddle (pairWords (pairWords (pairWords (encodeList ws) (encodeList rs))
      (pairWords (unary a) (ws.getD a []))) (pairWords (unary b) (ws.getD b [])))).headD false=true ↔
      ∀m, m<ws.length-(b+1) → innerProp ws rs a b (b+1+m) := by
  simp only [completeMiddle,succW,pairWith,firstWord_pair,secondWord_pair,appendWord_pair,constWord,
    unary_succ,dropWord_spec,unary_length]
  rw [allIdx_spec]
  simp only [List.length_drop,getD_drop]
  rfl

theorem completeOuter_spec (ws rs : List Complexity.Word) (a : Nat) :
    (completeOuter (pairWords (pairWords (encodeList ws) (encodeList rs))
      (pairWords (unary a) (ws.getD a [])))).headD false=true ↔
      ∀m, m<ws.length-(a+1) → ∀m', m'<ws.length-(a+1+m+1) → innerProp ws rs a (a+1+m) (a+1+m+1+m') := by
  simp only [completeOuter,succW,pairWith,firstWord_pair,secondWord_pair,appendWord_pair,constWord,
    unary_succ,dropWord_spec,unary_length]
  rw [allIdx_spec]
  simp only [List.length_drop,getD_drop,completeMiddle_spec]

theorem triple_iff (n : Nat) (P : Nat → Nat → Nat → Prop) :
    (∀i, i<n → ∀m, m<n-(i+1) → ∀m', m'<n-(i+1+m+1) → P i (i+1+m) (i+1+m+1+m')) ↔
      ∀a b c, a<b → b<c → c<n → P a b c := by
  constructor
  · intro h a b c hab hbc hcn
    have := h a (by omega) (b-a-1) (by omega) (c-b-1) (by omega)
    rw [show a+1+(b-a-1)+1+(c-b-1)=c by omega,show a+1+(b-a-1)=b by omega] at this
    exact this
  · intro h i hi m hm m' hm'
    exact h _ _ _ (by omega) (by omega) (by omega)

theorem completeW_spec {ws : List Complexity.Word} {vs : List Q3} (hvs : PointList ws vs)
    {rs : List Complexity.Word} {L : List FacetLabel} (hL : LabelList rs L) :
    (completeW (pairWords (encodeList ws) (encodeList rs))).headD false=true ↔
      ∀a b c, a<b → b<c → c<vs.length → supporting vs ⟨a,b,c⟩=true → (⟨a,b,c⟩ : FacetLabel)∈L := by
  have hlen := pointList_length hvs
  have h0 : ([] : Complexity.Word)=unary 0 := rfl
  simp only [completeW,pairWith,firstWord_pair,constWord]
  rw [h0,allIdx_spec]
  simp only [Nat.zero_add,completeOuter_spec]
  rw [triple_iff ws.length (innerProp ws rs),←hlen]
  apply forall_congr'; intro a
  apply forall_congr'; intro b
  apply forall_congr'; intro c
  constructor
  · intro h hab hbc hcn
    exact (innerProp_iff hvs hL a b c (by omega) (by omega) (by omega)).mp (h hab hbc (by omega))
  · intro h hab hbc hcn
    exact (innerProp_iff hvs hL a b c (by omega) (by omega) (by omega)).mpr (h hab hbc (by omega))

/-! ### The complete hull bit -/

def hullWord : Complexity.Word → Complexity.Word :=
  combine (· && ·) lenFourW (combine (· && ·) nodupW (combine (· && ·) fullDimW
    (combine (· && ·) sortedW (combine (· && ·) labelsW (combine (· && ·) coverW completeW)))))

/-- All-input registered polynomial time of the hull scan. -/
theorem hullWord_polyTime : PolyTime hullWord :=
  combine_polyTime _ _ _ lenFourW_polyTime (combine_polyTime _ _ _ nodupW_polyTime
    (combine_polyTime _ _ _ fullDimW_polyTime (combine_polyTime _ _ _ sortedW_polyTime
      (combine_polyTime _ _ _ labelsW_polyTime (combine_polyTime _ _ _ coverW_polyTime
        completeW_polyTime)))))

/-- Stage 3 meaning: on represented vertices and labels the single output bit
is exactly `hullFacets vs = some L`. -/
theorem hullWord_spec {ws : List Complexity.Word} {vs : List Q3} (hvs : PointList ws vs)
    {rs : List Complexity.Word} {L : List FacetLabel} (hL : LabelList rs L) :
    hullWord (pairWords (encodeList ws) (encodeList rs))=[decide (hullFacets vs=some L)] := by
  have hlen := pointList_length hvs
  rw [hullWord,combine_spec,combine_spec,combine_spec,combine_spec,combine_spec,combine_spec]
  simp only [List.headD_cons]
  apply congrArg (fun b => [b])
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff,hullFacets_eq_some_iff]
  have e1 := lenFourW_spec ws (encodeList rs)
  simp only [Bool.and_eq_true]
  rw [e1,List.headD_cons,decide_eq_true_iff,nodupW_spec hvs,sortedW_spec _ hL,labelsW_spec hvs hL,
    coverW_spec ws hL,completeW_spec hvs hL,hlen]
  unfold HullConditions
  constructor
  · rintro ⟨h1,h2,h3,h4,h5,h6,h7⟩
    rw [fullDimW_spec hvs (by omega)] at h3
    exact ⟨⟨h1,h2⟩,h3,h4,h5,h6,h7⟩
  · rintro ⟨⟨h1,h2⟩,h3,h4,h5,h6,h7⟩
    refine ⟨h1,h2,?_,h4,h5,h6,h7⟩
    rw [fullDimW_spec hvs (by omega)]
    exact h3

/-- With the redundant `checkAllSupports` conjunct of `meshFromData`. -/
theorem hullWord_accepts {ws : List Complexity.Word} {vs : List Q3} (hvs : PointList ws vs)
    {rs : List Complexity.Word} {L : List FacetLabel} (hL : LabelList rs L) :
    hullWord (pairWords (encodeList ws) (encodeList rs))=[hullAccepts vs L] := by
  rw [hullWord_spec hvs hL,hullAccepts_eq]

/-- For parsed data: represented vertex points and face records. -/
theorem hullWord_data (d : BinaryTarget.Data) {ws : List Complexity.Word} (hvs : PointList ws (points d))
    {rs : List Complexity.Word} (hF : FaceList rs d.faces) :
    hullWord (pairWords (encodeList ws) (encodeList rs))=[hullAccepts (points d) (faceLabels d)] :=
  hullWord_accepts hvs (faceList_labels hF)

end ConvexUnfolding.SectionG.HullScan
