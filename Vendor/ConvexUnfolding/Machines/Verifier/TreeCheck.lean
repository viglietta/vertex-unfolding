module

public import ConvexUnfolding.Machines.Verifier.LayoutBuild

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Registered `DeterministicTreeChecker.check`

`checkW` takes `encodeList ws`, the ordered face records in the format
`LayoutPlace.RepRecord`. Proved:

* `checkW_polyTime : PolyTime checkW` on every input word;
* `checkW_spec`: if `ws` represents `recs` elementwise (`Rel2 RepRecord ws recs`),
  then `checkW (encodeList ws) = [DeterministicTreeChecker.check recs]` for the
  unchanged inherited definition.

The four conjuncts are executed separately: `checkInput` (nonemptiness, every
positive area and exact area identity `checkArea`, every designated hinge
`LinkValid` with its parent lookup) is exact on every represented input;
`checkTree`, the per-face `checkMetrics` and `checkLayout` run on the registered
candidate `LayoutBuild.placedW` and are exact whenever `checkInput` holds. When
`checkInput` fails both sides are `false`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionG.TreeCheck

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.SignedRationalField
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionF.SupportingPlaneProgram
open ConvexUnfolding.SectionG.PairOverlap
open ConvexUnfolding.SectionG.LayoutTools
open ConvexUnfolding.SectionG.LayoutPlace
open ConvexUnfolding.SectionG.LayoutBuild
open ConvexUnfolding.TriangleSemantics
open ConvexUnfolding.RationalArea
open ConvexUnfolding.DeterministicTreeChecker

theorem all_range_getD {α : Type} (xs : List α) (d : α) (p : α → Bool) :
    xs.all p=(List.range xs.length).all (fun i => p (xs.getD i d)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons, ih, List.length_cons, range_succ_all]
    simp

/-! ### Point equalities -/

def eqPt3 (f g : Prog) : Prog :=
  combine (· && ·) (eqW (px f) (px g)) (combine (· && ·) (eqW (py f) (py g)) (eqW (pz f) (pz g)))

theorem eqPt3_polyTime (f g : Prog) (hf : PolyTime f) (hg : PolyTime g) : PolyTime (eqPt3 f g) :=
  combine_polyTime _ _ _ (eqW_polyTime _ _ (px_polyTime f hf) (px_polyTime g hg))
    (combine_polyTime _ _ _ (eqW_polyTime _ _ (py_polyTime f hf) (py_polyTime g hg))
      (eqW_polyTime _ _ (pz_polyTime f hf) (pz_polyTime g hg)))

theorem Q3_eq_iff (p q : Q3) : p=q ↔ p.x=q.x ∧ p.y=q.y ∧ p.z=q.z := by
  cases p; cases q; simp

theorem eqPt3_spec {f g : Prog} {w : Complexity.Word} {p q : Q3}
    (hf : RepresentsPoint (f w) p) (hg : RepresentsPoint (g w) q) :
    (eqPt3 f g w).headD false=decide (p=q) := by
  rw [eqPt3, combine_spec, combine_spec, eqW_spec (f:=px f) (g:=px g) hf.1 hg.1,
    eqW_spec (f:=py f) (g:=py g) hf.2.1 hg.2.1, eqW_spec (f:=pz f) (g:=pz g) hf.2.2 hg.2.2]
  simp only [List.headD_cons, ← Bool.decide_and]
  exact decide_iff_congr (Q3_eq_iff p q).symm

def eqPt2 (f g : Prog) : Prog := combine (· && ·) (eqW (fstP f) (fstP g)) (eqW (sndP f) (sndP g))

theorem eqPt2_polyTime (f g : Prog) (hf : PolyTime f) (hg : PolyTime g) : PolyTime (eqPt2 f g) :=
  combine_polyTime _ _ _ (eqW_polyTime _ _ (fstP_polyTime f hf) (fstP_polyTime g hg))
    (eqW_polyTime _ _ (sndP_polyTime f hf) (sndP_polyTime g hg))

theorem eqPt2_spec {f g : Prog} {w : Complexity.Word} {p q : Point Rat}
    (hf : RepPt (f w) p) (hg : RepPt (g w) q) :
    (eqPt2 f g w).headD false=decide (p=q) := by
  rw [eqPt2, combine_spec, eqW_spec (f:=fstP f) (g:=fstP g) hf.1 hg.1,
    eqW_spec (f:=sndP f) (g:=sndP g) hf.2 hg.2]
  simp only [List.headD_cons, ← Bool.decide_and]
  exact decide_iff_congr Prod.ext_iff.symm

/-! ### `checkInput` -/

def triCross : Prog := vcross (vsub (cB recTri) (cA recTri)) (vsub (cC recTri) (cA recTri))

/-- On one record: `decide (0<area) && checkArea face area`. -/
def areaTest : Prog :=
  combine (· && ·) (zeroLess recArea)
    (combine (· && ·) (nonzero recArea) (eqW (qmul recArea recArea) (vdot triCross triCross)))

theorem triCross_polyTime : PolyTime triCross :=
  vcross_polyTime _ _ (vsub_polyTime _ _ (cB_polyTime _ recTri_polyTime) (cA_polyTime _ recTri_polyTime))
    (vsub_polyTime _ _ (cC_polyTime _ recTri_polyTime) (cA_polyTime _ recTri_polyTime))

theorem areaTest_polyTime : PolyTime areaTest :=
  combine_polyTime _ _ _ (zeroLess_polyTime _ recArea_polyTime)
    (combine_polyTime _ _ _ (nonzero_polyTime _ recArea_polyTime)
      (eqW_polyTime _ _ (qmul_polyTime _ _ recArea_polyTime recArea_polyTime)
        (vdot_polyTime _ _ triCross_polyTime triCross_polyTime)))

theorem areaTest_spec {rW : Complexity.Word} {r : FaceRecord} (hr : RepRecord rW r) :
    (areaTest rW).headD false=(decide (0<r.area) &&
      BoundedDevelopmentCertificate.checkArea r.triangle r.area) := by
  have hs := hr.1
  have hc : RepresentsPoint (triCross rW)
      (cross3 (SpatialDevelopmentCertificate.sideU r.triangle)
        (SpatialDevelopmentCertificate.sideV r.triangle)) :=
    vcross_represents (vsub_represents hs.2.1 hs.1) (vsub_represents hs.2.2 hs.1)
  rw [areaTest, combine_spec, combine_spec, zeroLess_spec hr.2.1, nonzero_spec hr.2.1,
    eqW_spec (qmul_represents hr.2.1 hr.2.1) (vdot_represents hc hc)]
  rfl

/-- On `pairWords (pairWords records counter) record`: `i=0 ∨ LinkValid`. -/
def linkRec : Prog := secondWord
def linkCtr : Prog := fun v => secondWord (firstWord v)
def linkParent : Prog := fun v => nthWord (pairWords (firstWord (firstWord v)) (recParent (secondWord v)))

def linkTest : Prog :=
  combine (fun z r => !z || r) (isPos linkCtr)
    (combine (· && ·) (ctrLess (fun v => recParent (linkRec v)) linkCtr)
      (combine (fun e r => !e && r) (ctrEq (fun v => recLeft (linkRec v)) (fun v => recRight (linkRec v)))
        (combine (· && ·)
          (eqPt3 (cA (fun v => recTri (linkRec v)))
            (spatialCornerW (fun v => recTri (linkParent v)) (fun v => recLeft (linkRec v))))
          (eqPt3 (cB (fun v => recTri (linkRec v)))
            (spatialCornerW (fun v => recTri (linkParent v)) (fun v => recRight (linkRec v)))))))

theorem linkTest_polyTime : PolyTime linkTest := by
  have hrec : PolyTime linkRec := secondWord_polyTime
  have hctr : PolyTime linkCtr := secondWord_polyTime.comp firstWord_polyTime
  have hpar : PolyTime linkParent :=
    polyTime_comp (g:=nthWord) nthWord_polyTime
      (pairWith_polyTime _ _ (firstWord_polyTime.comp firstWord_polyTime)
        (polyTime_comp (g:=recParent) recParent_polyTime secondWord_polyTime))
  have hP := polyTime_comp (g:=recParent) recParent_polyTime hrec
  have hL := polyTime_comp (g:=recLeft) recLeft_polyTime hrec
  have hR := polyTime_comp (g:=recRight) recRight_polyTime hrec
  have hT := polyTime_comp (g:=recTri) recTri_polyTime hrec
  have hTp := polyTime_comp (g:=recTri) recTri_polyTime hpar
  exact combine_polyTime _ _ _ (isPos_polyTime _ hctr)
    (combine_polyTime _ _ _ (ctrLess_polyTime _ _ hP hctr)
      (combine_polyTime _ _ _ (ctrEq_polyTime _ _ hL hR)
        (combine_polyTime _ _ _
          (eqPt3_polyTime _ _ (cA_polyTime _ hT) (selW_polyTime _ _ _ _ hL
            (cA_polyTime _ hTp) (cB_polyTime _ hTp) (cC_polyTime _ hTp)))
          (eqPt3_polyTime _ _ (cB_polyTime _ hT) (selW_polyTime _ _ _ _ hR
            (cA_polyTime _ hTp) (cB_polyTime _ hTp) (cC_polyTime _ hTp))))))

theorem fin_ne_iff (a b : Fin 3) : a≠b ↔ a.val≠b.val := by
  constructor
  · intro h he; exact h (Fin.ext he)
  · intro h he; exact h (congrArg Fin.val he)

theorem link_bool (A B C D : Prop) [Decidable A] [Decidable B] [Decidable C] [Decidable D] :
    (decide A && (!decide B && (decide C && decide D)))=decide (A ∧ ¬B ∧ C ∧ D) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hD : D <;> simp [hA, hB, hC, hD]

theorem linkValid_iff (recs : Input) (i : Nat) :
    LinkValid recs i ↔ (parent recs i<i ∧ ¬(left recs i).val=(right recs i).val ∧
      (face recs i).a=ConnectedDevelopment.spatialCorner (face recs (parent recs i)) (left recs i) ∧
      (face recs i).b=ConnectedDevelopment.spatialCorner (face recs (parent recs i)) (right recs i)) := by
  unfold LinkValid
  rw [fin_ne_iff]

theorem linkTest_spec (ws : List Complexity.Word) (recs : Input) (hrec : Rel2 RepRecord ws recs)
    (i : Nat) (hi : i<recs.length) :
    (linkTest (pairWords (pairWords (encodeList ws) (List.replicate i true)) (ws.getD i []))).headD false=
      (decide (i=0) || decide (LinkValid recs i)) := by
  have hlen : ws.length=recs.length := LayoutTools.Rel2.length_eq hrec
  have hr : RepRecord (ws.getD i []) (record recs i) :=
    LayoutTools.Rel2.getD hrec [] defaultRecord i (by omega)
  generalize hv : pairWords (pairWords (encodeList ws) (List.replicate i true)) (ws.getD i [])=v
  have hctr : linkCtr v=List.replicate i true := by rw [← hv]; simp [linkCtr]
  have hrecv : linkRec v=ws.getD i [] := by rw [← hv]; simp [linkRec]
  have hP : (fun v => recParent (linkRec v)) v=List.replicate (parent recs i) true := by
    simp only [hrecv]; exact hr.2.2.1
  have hL : (fun v => recLeft (linkRec v)) v=List.replicate (left recs i).val true := by
    simp only [hrecv]; exact hr.2.2.2.1
  have hR : (fun v => recRight (linkRec v)) v=List.replicate (right recs i).val true := by
    simp only [hrecv]; exact hr.2.2.2.2
  have hT : RepSpatial ((fun v => recTri (linkRec v)) v) (face recs i) := by
    simp only [hrecv]; exact hr.1
  have hz : (isPos linkCtr v).headD false=!decide (i=0) := by
    rw [isPos_spec _ _ i hctr]
    cases i <;> simp
  have hlt : (ctrLess (fun v => recParent (linkRec v)) linkCtr v).headD false=
      decide (parent recs i<i) := by
    rw [ctrLess_spec (fun v => recParent (linkRec v)) linkCtr v (parent recs i) i hP hctr,
      List.headD_cons]
  have heq : (ctrEq (fun v => recLeft (linkRec v)) (fun v => recRight (linkRec v)) v).headD false=
      decide ((left recs i).val=(right recs i).val) := by
    rw [ctrEq_spec (fun v => recLeft (linkRec v)) (fun v => recRight (linkRec v)) v _ _ hL hR,
      List.headD_cons]
  simp only [linkTest, combine_spec, List.headD_cons, hz, hlt, heq, Bool.not_not]
  by_cases h0 : i=0
  · simp [h0]
  rw [decide_eq_false h0, Bool.false_or, Bool.false_or]
  by_cases hp : parent recs i<i
  · have hpr : RepRecord (ws.getD (parent recs i) []) (record recs (parent recs i)) :=
      LayoutTools.Rel2.getD hrec [] defaultRecord (parent recs i) (by omega)
    have hpw : (fun v => recTri (linkParent v)) v=recTri (ws.getD (parent recs i) []) := by
      rw [← hv]
      simp only [linkParent, firstWord_pair, secondWord_pair, nthWord_spec]
      rw [hr.2.2.1, List.length_replicate]
      rfl
    have hTp : RepSpatial ((fun v => recTri (linkParent v)) v) (face recs (parent recs i)) := by
      rw [hpw]; exact hpr.1
    have h1 := eqPt3_spec (f:=cA (fun v => recTri (linkRec v)))
      (g:=spatialCornerW (fun v => recTri (linkParent v)) (fun v => recLeft (linkRec v)))
      hT.1 (spatialCornerW_rep hTp hL)
    have h2 := eqPt3_spec (f:=cB (fun v => recTri (linkRec v)))
      (g:=spatialCornerW (fun v => recTri (linkParent v)) (fun v => recRight (linkRec v)))
      hT.2.1 (spatialCornerW_rep hTp hR)
    rw [h1, h2, link_bool]
    exact decide_iff_congr (linkValid_iff recs i).symm
  · have hnl : ¬LinkValid recs i := fun h => hp h.1
    rw [decide_eq_false hp, decide_eq_false hnl, Bool.false_and]

def linkW : Prog := fun w => allIdxW linkTest (pairWords w w)

theorem linkW_polyTime : PolyTime linkW :=
  polyTime_comp (g:=allIdxW linkTest) (allIdxW_polyTime linkTest linkTest_polyTime) duplicate_polyTime

/-- The registered `checkInput`. -/
def inputW : Prog :=
  combine (· && ·) (combine (· && ·) nonemptyWord (allWord areaTest)) linkW

theorem inputW_polyTime : PolyTime inputW :=
  combine_polyTime _ _ _
    (combine_polyTime _ _ _ nonemptyWord_polyTime (allWord_polyTime _ areaTest_polyTime))
    linkW_polyTime

theorem nonempty_encodeList (ws : List Complexity.Word) :
    decide (encodeList ws≠[])=decide (0<ws.length) := by
  cases ws with
  | nil => simp [encodeList]
  | cons x xs => simp [encodeList, pairWords_ne_nil]

theorem inputW_spec (ws : List Complexity.Word) (recs : Input) (hrec : Rel2 RepRecord ws recs) :
    inputW (encodeList ws)=[checkInput recs] := by
  have hlen : ws.length=recs.length := LayoutTools.Rel2.length_eq hrec
  rw [inputW, combine_spec, combine_spec, nonemptyWord_spec, allWord_spec, linkW, allIdxW_spec,
    idxAll_range, List.headD_cons, List.headD_cons, List.headD_cons, nonempty_encodeList,
    all_range_getD ws [], hlen, checkInput]
  have hA : ((List.range recs.length).all fun i => (areaTest (ws.getD i [])).headD false)=
      (List.range recs.length).all (fun i =>
        decide (0<area recs i) && BoundedDevelopmentCertificate.checkArea (face recs i) (area recs i)) := by
    apply range_all_congr
    intro i hi
    exact areaTest_spec (LayoutTools.Rel2.getD hrec [] defaultRecord i (by omega))
  have hB : ((List.range recs.length).all fun i =>
      (linkTest (pairWords (pairWords (encodeList ws) (List.replicate (0+i) true))
        (ws.getD i []))).headD false)=
      (List.range recs.length).all (fun i => decide (i=0) || decide (LinkValid recs i)) := by
    apply range_all_congr
    intro i hi
    rw [Nat.zero_add]
    exact linkTest_spec ws recs hrec i hi
  rw [hA, hB, List.headD_cons]

/-! ### `checkTree` and `checkMetrics` on the placed candidate -/

/-- On `pairWords (pairWords placed counter) record`. -/
def tqi : Prog := fun v => nthWord (pairWords (firstWord (firstWord v)) (secondWord (firstWord v)))
def tqp : Prog := fun v => nthWord (pairWords (firstWord (firstWord v)) (recParent (secondWord v)))

theorem tqi_polyTime : PolyTime tqi :=
  polyTime_comp (g:=nthWord) nthWord_polyTime
    (pairWith_polyTime _ _ (firstWord_polyTime.comp firstWord_polyTime)
      (secondWord_polyTime.comp firstWord_polyTime))
theorem tqp_polyTime : PolyTime tqp :=
  polyTime_comp (g:=nthWord) nthWord_polyTime
    (pairWith_polyTime _ _ (firstWord_polyTime.comp firstWord_polyTime)
      (polyTime_comp (g:=recParent) recParent_polyTime secondWord_polyTime))

def treeTest : Prog :=
  combine (fun z r => !z || r) (isPos linkCtr)
    (combine (· && ·) (ctrLess (fun v => recParent (linkRec v)) linkCtr)
      (combine (· && ·) (eqPt2 (cA tqi) (cornerW tqp (fun v => recLeft (linkRec v))))
        (eqPt2 (cB tqi) (cornerW tqp (fun v => recRight (linkRec v))))))

theorem treeTest_polyTime : PolyTime treeTest := by
  have hrec : PolyTime linkRec := secondWord_polyTime
  have hctr : PolyTime linkCtr := secondWord_polyTime.comp firstWord_polyTime
  have hP := polyTime_comp (g:=recParent) recParent_polyTime hrec
  have hL := polyTime_comp (g:=recLeft) recLeft_polyTime hrec
  have hR := polyTime_comp (g:=recRight) recRight_polyTime hrec
  exact combine_polyTime _ _ _ (isPos_polyTime _ hctr)
    (combine_polyTime _ _ _ (ctrLess_polyTime _ _ hP hctr)
      (combine_polyTime _ _ _
        (eqPt2_polyTime _ _ (cA_polyTime _ tqi_polyTime) (cornerW_polyTime _ _ tqp_polyTime hL))
        (eqPt2_polyTime _ _ (cB_polyTime _ tqi_polyTime) (cornerW_polyTime _ _ tqp_polyTime hR))))

def metricTest : Prog :=
  combine (· && ·)
    (eqW (sqP (subP (cB tqi) (cA tqi)))
      (vdot (vsub (cB (fun v => recTri (linkRec v))) (cA (fun v => recTri (linkRec v))))
        (vsub (cB (fun v => recTri (linkRec v))) (cA (fun v => recTri (linkRec v))))))
    (combine (· && ·)
      (eqW (sqP (subP (cC tqi) (cA tqi)))
        (vdot (vsub (cC (fun v => recTri (linkRec v))) (cA (fun v => recTri (linkRec v))))
          (vsub (cC (fun v => recTri (linkRec v))) (cA (fun v => recTri (linkRec v))))))
      (eqW (sqP (subP (cB tqi) (cC tqi)))
        (vdot (vsub (vsub (cB (fun v => recTri (linkRec v))) (cA (fun v => recTri (linkRec v))))
            (vsub (cC (fun v => recTri (linkRec v))) (cA (fun v => recTri (linkRec v)))))
          (vsub (vsub (cB (fun v => recTri (linkRec v))) (cA (fun v => recTri (linkRec v))))
            (vsub (cC (fun v => recTri (linkRec v))) (cA (fun v => recTri (linkRec v))))))))

theorem metricTest_polyTime : PolyTime metricTest := by
  have hT := polyTime_comp (g:=recTri) recTri_polyTime (secondWord_polyTime : PolyTime linkRec)
  have hA := cA_polyTime _ hT
  have hB := cB_polyTime _ hT
  have hC := cC_polyTime _ hT
  have hU := vsub_polyTime _ _ hB hA
  have hV := vsub_polyTime _ _ hC hA
  have qA := cA_polyTime _ tqi_polyTime
  have qB := cB_polyTime _ tqi_polyTime
  have qC := cC_polyTime _ tqi_polyTime
  exact combine_polyTime _ _ _
    (eqW_polyTime _ _ (sqP_polyTime _ (subP_polyTime _ _ qB qA)) (vdot_polyTime _ _ hU hU))
    (combine_polyTime _ _ _
      (eqW_polyTime _ _ (sqP_polyTime _ (subP_polyTime _ _ qC qA)) (vdot_polyTime _ _ hV hV))
      (eqW_polyTime _ _ (sqP_polyTime _ (subP_polyTime _ _ qB qC))
        (vdot_polyTime _ _ (vsub_polyTime _ _ hU hV) (vsub_polyTime _ _ hU hV))))

section Placed

variable (ws ps : List Complexity.Word) (recs : Input)
  (hrec : Rel2 RepRecord ws recs)
  (hps : Rel2 RepTri ps ((List.range recs.length).map (candidate recs)))

include hrec hps in
theorem treeTest_spec (i : Nat) (hi : i<recs.length) :
    (treeTest (pairWords (pairWords (encodeList ps) (List.replicate i true)) (ws.getD i []))).headD false=
      (decide (i=0) || (decide (parent recs i<i) &&
        decide ((candidate recs i).a=RationalTreeDevelopment.corner (candidate recs (parent recs i)) (left recs i)) &&
        decide ((candidate recs i).b=RationalTreeDevelopment.corner (candidate recs (parent recs i)) (right recs i)))) := by
  have hlen : ws.length=recs.length := LayoutTools.Rel2.length_eq hrec
  have hpl : ps.length=recs.length := by simpa using LayoutTools.Rel2.length_eq hps
  have hr : RepRecord (ws.getD i []) (record recs i) :=
    LayoutTools.Rel2.getD hrec [] defaultRecord i (by omega)
  have hrep : ∀ j, j<recs.length → RepTri (ps.getD j []) (candidate recs j) := by
    intro j hj
    have := LayoutTools.Rel2.getD hps [] (candidate recs 0) j (by omega)
    rwa [LayoutScan.getD_range_map _ _ _ _ hj] at this
  generalize hv : pairWords (pairWords (encodeList ps) (List.replicate i true)) (ws.getD i [])=v
  have hctr : linkCtr v=List.replicate i true := by rw [← hv]; simp [linkCtr]
  have hrecv : linkRec v=ws.getD i [] := by rw [← hv]; simp [linkRec]
  have hP : (fun v => recParent (linkRec v)) v=List.replicate (parent recs i) true := by
    simp only [hrecv]; exact hr.2.2.1
  have hL : (fun v => recLeft (linkRec v)) v=List.replicate (left recs i).val true := by
    simp only [hrecv]; exact hr.2.2.2.1
  have hR : (fun v => recRight (linkRec v)) v=List.replicate (right recs i).val true := by
    simp only [hrecv]; exact hr.2.2.2.2
  have hz : (isPos linkCtr v).headD false=!decide (i=0) := by
    rw [isPos_spec _ _ i hctr]
    cases i <;> simp
  have hlt : (ctrLess (fun v => recParent (linkRec v)) linkCtr v).headD false=
      decide (parent recs i<i) := by
    rw [ctrLess_spec (fun v => recParent (linkRec v)) linkCtr v (parent recs i) i hP hctr,
      List.headD_cons]
  simp only [treeTest, combine_spec, List.headD_cons, hz, hlt, Bool.not_not]
  by_cases h0 : i=0
  · simp [h0]
  rw [decide_eq_false h0, Bool.false_or, Bool.false_or]
  by_cases hp : parent recs i<i
  · have hqi : RepTri (tqi v) (candidate recs i) := by
      rw [← hv]
      simp only [tqi, firstWord_pair, secondWord_pair, nthWord_spec, List.length_replicate]
      exact hrep i hi
    have hqp : RepTri (tqp v) (candidate recs (parent recs i)) := by
      rw [← hv]
      simp only [tqp, firstWord_pair, secondWord_pair, nthWord_spec]
      rw [hr.2.2.1, List.length_replicate]
      exact hrep (parent recs i) (by omega)
    have h1 := eqPt2_spec (f:=cA tqi) (g:=cornerW tqp (fun v => recLeft (linkRec v)))
      hqi.1 (cornerW_rep hqp hL)
    have h2 := eqPt2_spec (f:=cB tqi) (g:=cornerW tqp (fun v => recRight (linkRec v)))
      hqi.2.1 (cornerW_rep hqp hR)
    rw [h1, h2, Bool.and_assoc]
  · rw [decide_eq_false hp, Bool.false_and, Bool.false_and, Bool.false_and]

include hrec hps in
theorem metricTest_spec (i : Nat) (hi : i<recs.length) :
    (metricTest (pairWords (pairWords (encodeList ps) (List.replicate i true)) (ws.getD i []))).headD false=
      BoundedDevelopmentCertificate.checkMetrics (candidate recs i) (face recs i) := by
  have hlen : ws.length=recs.length := LayoutTools.Rel2.length_eq hrec
  have hpl : ps.length=recs.length := by simpa using LayoutTools.Rel2.length_eq hps
  have hr : RepRecord (ws.getD i []) (record recs i) :=
    LayoutTools.Rel2.getD hrec [] defaultRecord i (by omega)
  generalize hv : pairWords (pairWords (encodeList ps) (List.replicate i true)) (ws.getD i [])=v
  have hrecv : linkRec v=ws.getD i [] := by rw [← hv]; simp [linkRec]
  have hqi : RepTri (tqi v) (candidate recs i) := by
    have := LayoutTools.Rel2.getD hps [] (candidate recs 0) i (by omega)
    rw [LayoutScan.getD_range_map _ _ _ _ hi] at this
    rw [← hv]
    simp only [tqi, firstWord_pair, secondWord_pair, nthWord_spec, List.length_replicate]
    exact this
  have hT : RepSpatial ((fun v => recTri (linkRec v)) v) (face recs i) := by
    simp only [hrecv]; exact hr.1
  have hU := vsub_represents (f:=cB (fun v => recTri (linkRec v))) (g:=cA (fun v => recTri (linkRec v)))
    hT.2.1 hT.1
  have hV := vsub_represents (f:=cC (fun v => recTri (linkRec v))) (g:=cA (fun v => recTri (linkRec v)))
    hT.2.2 hT.1
  rw [metricTest, combine_spec, combine_spec,
    eqW_spec (sqP_rep (subP_rep (u:=cB tqi) (v:=cA tqi) hqi.2.1 hqi.1)) (vdot_represents hU hU),
    eqW_spec (sqP_rep (subP_rep (u:=cC tqi) (v:=cA tqi) hqi.2.2 hqi.1)) (vdot_represents hV hV),
    eqW_spec (sqP_rep (subP_rep (u:=cB tqi) (v:=cC tqi) hqi.2.1 hqi.2.2))
      (vdot_represents (vsub_represents hU hV) (vsub_represents hU hV))]
  simp only [List.headD_cons, BoundedDevelopmentCertificate.checkMetrics,
    SpatialDevelopmentCertificate.Develops, RationalTreeDevelopment.embed_self, ← Bool.decide_and]
  exact decide_iff_congr Iff.rfl

end Placed

def treeW : Prog := fun w => allIdxW treeTest (pairWords (placedW w) w)
def metricsW : Prog := fun w => allIdxW metricTest (pairWords (placedW w) w)

theorem treeW_polyTime : PolyTime treeW := by
  have h := polyTime_comp (g:=allIdxW treeTest) (allIdxW_polyTime _ treeTest_polyTime)
    (pairWith_polyTime _ _ placedW_polyTime polyTime_id)
  exact polyTime_congr (fun w => rfl) h

theorem metricsW_polyTime : PolyTime metricsW := by
  have h := polyTime_comp (g:=allIdxW metricTest) (allIdxW_polyTime _ metricTest_polyTime)
    (pairWith_polyTime _ _ placedW_polyTime polyTime_id)
  exact polyTime_congr (fun w => rfl) h

/-! ### The complete checker -/

def checkW : Prog :=
  combine (· && ·) (combine (· && ·) (combine (· && ·) inputW treeW) metricsW)
    (fun w => LayoutScan.layoutW (placedW w))

theorem checkW_polyTime : PolyTime checkW :=
  combine_polyTime _ _ _
    (combine_polyTime _ _ _ (combine_polyTime _ _ _ inputW_polyTime treeW_polyTime) metricsW_polyTime)
    (polyTime_comp (g:=LayoutScan.layoutW) LayoutScan.layoutW_polyTime placedW_polyTime)

/-- Exact agreement with the unchanged inherited `DeterministicTreeChecker.check`
on every represented record list. -/
theorem checkW_spec (ws : List Complexity.Word) (recs : Input) (hrec : Rel2 RepRecord ws recs) :
    checkW (encodeList ws)=[check recs] := by
  have hlen : ws.length=recs.length := LayoutTools.Rel2.length_eq hrec
  rw [checkW, combine_spec, combine_spec, combine_spec, inputW_spec ws recs hrec]
  simp only [List.headD_cons]
  unfold check
  by_cases hin : checkInput recs=true
  · have hv : InputValid recs := (checkInput_correct recs).mp hin
    obtain ⟨ps, hpw, hps⟩ := placedW_spec ws recs hrec hv
    have hpl : ps.length=recs.length := by simpa using LayoutTools.Rel2.length_eq hps
    rw [treeW, metricsW, hpw, LayoutScan.layoutW_spec ps recs.length (candidate recs) hps]
    simp only [allIdxW_spec, idxAll_range, Nat.zero_add, List.headD_cons, hlen]
    have hT : ((List.range recs.length).all fun i =>
        (treeTest (pairWords (pairWords (encodeList ps) (List.replicate i true)) (ws.getD i []))).headD false)=
        checkTree recs (candidate recs) := by
      rw [checkTree]
      apply range_all_congr
      intro i hi
      rw [treeTest_spec ws ps recs hrec hps i hi]
    have hM : ((List.range recs.length).all fun i =>
        (metricTest (pairWords (pairWords (encodeList ps) (List.replicate i true)) (ws.getD i []))).headD false)=
        (List.range recs.length).all (fun i =>
          BoundedDevelopmentCertificate.checkMetrics (candidate recs i) (face recs i)) := by
      apply range_all_congr
      intro i hi
      exact metricTest_spec ws ps recs hrec hps i hi
    rw [hT, hM]
  · have hf : checkInput recs=false := by cases h : checkInput recs <;> simp_all
    simp [hf]

end ConvexUnfolding.SectionG.TreeCheck
