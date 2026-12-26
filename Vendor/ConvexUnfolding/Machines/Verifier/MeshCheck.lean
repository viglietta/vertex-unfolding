module

public import ConvexUnfolding.Machines.Verifier.MeshRecords
public import ConvexUnfolding.Input.GeometricDataValidity
public import ConvexUnfolding.Input.MeshValidationComplete

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# `checkMesh` and the `hparse` hypothesis

Input format of `checkMeshW`: `pairWords (encodeList fws) (encodeList (m.edges.map edgeWordOf))`,
where `PairOverlap.Rel2 MeshRecords.RepFace fws m.faces`. A face word is
`pairWords (pairWords pa (pairWords pb pc)) area`, with represented points and a represented area.

Proved here:
* `areaT_spec`: positivity plus `BoundedDevelopmentCertificate.checkArea` on a represented face.
* `edgeT_spec`: `decide (EdgeValid m E)` for an edge record.
* `checkMeshW_polyTime`, `checkMeshW_spec`: `checkMeshW … = [MaskAdapter.checkMesh m]`.
* `parseOkW_polyTime`, `hparse_discharged`:
  `(parseOkW bits).headD false = (BinaryTarget.parseMesh bits).isSome`, for every word `bits`.
  This is the `hparse` hypothesis of `PaddedAssembly.verifier_of_stages`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionG.MeshCheck

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionF.SupportingPlaneProgram
open ConvexUnfolding.SectionG.EdgeWordTools
open ConvexUnfolding.SectionG.EdgeRecords (ctr ctr_length edgeWordOf edgesWord_spec)
open ConvexUnfolding.SectionG.RouteTraversal (q1 q2 q3 q4 q5 q6 q1_polyTime q2_polyTime q3_polyTime
  q4_polyTime q5_polyTime q6_polyTime qcomp countW countW_spec countW_polyTime visitAt_eq getD_map_lt edgeAt_eq)
open ConvexUnfolding.SectionG.RouteCheck (andW notW eqW andW_spec notW_spec eqW_spec andW_polyTime
  notW_polyTime eqW_polyTime allIdxW allIdxW_spec allIdxW_polyTime all_range_congr tV tV_polyTime)
open ConvexUnfolding.SectionG.MeshRecords
open ConvexUnfolding.SectionG.EdgeIntegration

set_option linter.unusedSimpArgs false

/-! ### Rational and point equality -/

theorem rat_sub_eq_zero (p q : Rat) : p-q=0 ↔ p=q := by
  constructor
  · intro h; grind
  · intro h; subst h; grind

def eqQ (f g : Word → Word) : Word → Word := notW (nonzero (qsub f g))

theorem eqQ_polyTime (f g : Word → Word) (hf : PolyTime f) (hg : PolyTime g) : PolyTime (eqQ f g) :=
  notW_polyTime _ (nonzero_polyTime _ (qsub_polyTime _ _ hf hg))

theorem eqQ_spec {f g : Word → Word} {w : Word} {p q : Rat} (hf : Represents (f w) p) (hg : Represents (g w) q) :
    eqQ f g w=[decide (p=q)] := by
  rw [eqQ,notW_spec,nonzero_spec (qsub_represents hf hg)]
  apply congrArg (fun b => [b])
  apply Bool.eq_iff_iff.mpr
  simp [rat_sub_eq_zero]

def eqPt (P Q : Word → Word) : Word → Word :=
  andW (eqQ (px P) (px Q)) (andW (eqQ (py P) (py Q)) (eqQ (pz P) (pz Q)))

theorem eqPt_polyTime (P Q : Word → Word) (hP : PolyTime P) (hQ : PolyTime Q) : PolyTime (eqPt P Q) :=
  andW_polyTime _ _ (eqQ_polyTime _ _ (px_polyTime P hP) (px_polyTime Q hQ))
    (andW_polyTime _ _ (eqQ_polyTime _ _ (py_polyTime P hP) (py_polyTime Q hQ))
      (eqQ_polyTime _ _ (pz_polyTime P hP) (pz_polyTime Q hQ)))

theorem q3_eq (p q : Q3) : decide (p=q)=(decide (p.x=q.x) && (decide (p.y=q.y) && decide (p.z=q.z))) := by
  cases p; cases q
  apply Bool.eq_iff_iff.mpr
  simp [Q3.mk.injEq]

theorem eqPt_spec {P Q : Word → Word} {w : Word} {p q : Q3} (hP : RepresentsPoint (P w) p)
    (hQ : RepresentsPoint (Q w) q) : eqPt P Q w=[decide (p=q)] := by
  simp only [eqPt,andW_spec,eqQ_spec (f:=px P) (g:=px Q) hP.1 hQ.1,eqQ_spec (f:=py P) (g:=py Q) hP.2.1 hQ.2.1,
    eqQ_spec (f:=pz P) (g:=pz Q) hP.2.2 hQ.2.2,List.headD_cons,q3_eq]

/-! ### Faces -/

def fA (w : Word) : Word := firstWord (firstWord w)
def fB (w : Word) : Word := firstWord (secondWord (firstWord w))
def fC (w : Word) : Word := secondWord (secondWord (firstWord w))
def fArea (w : Word) : Word := secondWord w

theorem fA_polyTime : PolyTime fA := firstWord_polyTime.comp firstWord_polyTime
theorem fB_polyTime : PolyTime fB := q2_polyTime.comp firstWord_polyTime
theorem fC_polyTime : PolyTime fC := (secondWord_polyTime.comp secondWord_polyTime).comp firstWord_polyTime

def crossW : Word → Word := vcross (vsub fB fA) (vsub fC fA)

/-- `[0 < area && checkArea triangle area]` on a face word. -/
def areaT : Word → Word :=
  andW (zeroLess fArea) (andW (nonzero fArea) (eqQ (qmul fArea fArea) (vdot crossW crossW)))

theorem areaT_polyTime : PolyTime areaT := by
  have hc : PolyTime crossW := vcross_polyTime _ _ (vsub_polyTime _ _ fB_polyTime fA_polyTime)
    (vsub_polyTime _ _ fC_polyTime fA_polyTime)
  exact andW_polyTime _ _ (zeroLess_polyTime _ secondWord_polyTime)
    (andW_polyTime _ _ (nonzero_polyTime _ secondWord_polyTime)
      (eqQ_polyTime _ _ (qmul_polyTime _ _ secondWord_polyTime secondWord_polyTime) (vdot_polyTime _ _ hc hc)))

theorem areaT_spec (w : Word) (F : MaskAdapter.Face) (h : RepFace w F) :
    areaT w=[decide (0<F.area) && BoundedDevelopmentCertificate.checkArea F.triangle F.area] := by
  obtain ⟨⟨ha,hb,hc⟩,har⟩ := h
  have hA : RepresentsPoint (fA w) F.triangle.a := ha
  have hB : RepresentsPoint (fB w) F.triangle.b := hb
  have hC : RepresentsPoint (fC w) F.triangle.c := hc
  have hR : Represents (fArea w) F.area := har
  have hcr : RepresentsPoint (crossW w) (cross3 (SpatialDevelopmentCertificate.sideU F.triangle)
      (SpatialDevelopmentCertificate.sideV F.triangle)) :=
    vcross_represents (vsub_represents hB hA) (vsub_represents hC hA)
  have hsq : Represents (vdot crossW crossW w) (sq3 (cross3 (SpatialDevelopmentCertificate.sideU F.triangle)
      (SpatialDevelopmentCertificate.sideV F.triangle))) := vdot_represents hcr hcr
  simp only [areaT,andW_spec,zeroLess_spec hR,nonzero_spec hR,eqQ_spec (qmul_represents hR hR) hsq,
    List.headD_cons,BoundedDevelopmentCertificate.checkArea]

/-! ### Edges -/

def eN (t : Word) : Word := firstWord (firstWord t)
def eF (t : Word) : Word := secondWord (firstWord t)
def eX (t : Word) : Word := tV t
def g0 (t : Word) : Word := firstWord (nthWord (pairWords (eF t) (q1 (eX t))))
def g1 (t : Word) : Word := firstWord (nthWord (pairWords (eF t) (q2 (eX t))))

/-- `[EdgeValid m E]` on `pairWords (pairWords nC faces) (pairWords eC edgeWord)`. -/
def edgeT : Word → Word :=
  andW (fun t => lenLE (pairWords (pairWords [] (q1 (eX t))) (eN t)))
    (andW (fun t => lenLE (pairWords (pairWords [] (q2 (eX t))) (eN t)))
      (andW (notW (eqW (fun t => q1 (eX t)) (fun t => q2 (eX t))))
        (andW (notW (eqW (fun t => q3 (eX t)) (fun t => q4 (eX t))))
          (andW (notW (eqW (fun t => q5 (eX t)) (fun t => q6 (eX t))))
            (andW (eqPt (sel g0 (fun t => q3 (eX t))) (sel g1 (fun t => q5 (eX t))))
              (eqPt (sel g0 (fun t => q4 (eX t))) (sel g1 (fun t => q6 (eX t)))))))))

theorem edgeT_polyTime : PolyTime edgeT := by
  have hX : ∀q : Word → Word, PolyTime q → PolyTime (fun t => q (eX t)) := fun q hq => qcomp q eX hq tV_polyTime
  have hN : PolyTime eN := firstWord_polyTime.comp firstWord_polyTime
  have hF : PolyTime eF := secondWord_polyTime.comp firstWord_polyTime
  have h0 : PolyTime g0 := polyTime_comp (g:=firstWord) firstWord_polyTime (polyTime_comp (g:=nthWord)
    nthWord_polyTime (pairWith_polyTime _ _ hF (hX q1 q1_polyTime)))
  have h1 : PolyTime g1 := polyTime_comp (g:=firstWord) firstWord_polyTime (polyTime_comp (g:=nthWord)
    nthWord_polyTime (pairWith_polyTime _ _ hF (hX q2 q2_polyTime)))
  have hlt : ∀q : Word → Word, PolyTime q → PolyTime (fun t => lenLE (pairWords (pairWords [] (q (eX t))) (eN t))) :=
    fun q hq => polyTime_comp (g:=lenLE) lenLE_polyTime (pairWith_polyTime _ _ (pair_const_polyTime _ _ (hX q hq)) hN)
  have hne : ∀q r : Word → Word, PolyTime q → PolyTime r →
      PolyTime (notW (eqW (fun t => q (eX t)) (fun t => r (eX t)))) :=
    fun q r hq hr => notW_polyTime _ (eqW_polyTime _ _ (hX q hq) (hX r hr))
  exact andW_polyTime _ _ (hlt q1 q1_polyTime) (andW_polyTime _ _ (hlt q2 q2_polyTime)
    (andW_polyTime _ _ (hne q1 q2 q1_polyTime q2_polyTime) (andW_polyTime _ _ (hne q3 q4 q3_polyTime q4_polyTime)
      (andW_polyTime _ _ (hne q5 q6 q5_polyTime q6_polyTime)
        (andW_polyTime _ _ (eqPt_polyTime _ _ (sel_polyTime _ _ h0 (hX q3 q3_polyTime))
          (sel_polyTime _ _ h1 (hX q5 q5_polyTime)))
          (eqPt_polyTime _ _ (sel_polyTime _ _ h0 (hX q4 q4_polyTime)) (sel_polyTime _ _ h1 (hX q6 q6_polyTime))))))))

theorem fin_ne (a b : Fin 3) : (!decide (a.val=b.val))=decide (a≠b) := by
  apply Bool.eq_iff_iff.mpr; simp [Fin.ext_iff]

theorem edgeT_spec (m : MaskAdapter.Mesh) (fws : List Word) (hf : PairOverlap.Rel2 RepFace fws m.faces)
    (e : Nat) (E : MaskAdapter.Edge) :
    edgeT (pairWords (pairWords (ctr m.faces.length) (encodeList fws)) (pairWords (ctr e) (edgeWordOf E)))=
      [decide (MaskAdapter.EdgeValid m E)] := by
  have hx : eX (pairWords (pairWords (ctr m.faces.length) (encodeList fws)) (pairWords (ctr e) (edgeWordOf E)))=
      edgeWordOf E := by simp [eX,tV]
  have hlt : ∀(k : Nat), lenLE (pairWords (pairWords [] (ctr k)) (ctr m.faces.length))=[decide (k<m.faces.length)] := by
    intro k
    rw [lenLE_pair]
    apply congrArg (fun b => [b]); apply Bool.eq_iff_iff.mpr
    simp only [Complexity.pairWords_length,ctr_length,List.length_nil,decide_eq_true_eq]; omega
  have hN : eN (pairWords (pairWords (ctr m.faces.length) (encodeList fws)) (pairWords (ctr e) (edgeWordOf E)))=
      ctr m.faces.length := by simp [eN]
  have hg0 : g0 (pairWords (pairWords (ctr m.faces.length) (encodeList fws)) (pairWords (ctr e) (edgeWordOf E)))=
      firstWord (fws.getD E.face0 []) := by
    simp only [g0,eF,firstWord_pair,secondWord_pair,hx]
    simp [q1,edgeWordOf,nthWord_spec]
  have hg1 : g1 (pairWords (pairWords (ctr m.faces.length) (encodeList fws)) (pairWords (ctr e) (edgeWordOf E)))=
      firstWord (fws.getD E.face1 []) := by
    simp only [g1,eF,firstWord_pair,secondWord_pair,hx]
    simp [q2,edgeWordOf,nthWord_spec]
  generalize pairWords (pairWords (ctr m.faces.length) (encodeList fws)) (pairWords (ctr e) (edgeWordOf E))=T
    at hx hN hg0 hg1 ⊢
  have hfin : ∀(q : Word → Word) (k : Fin 3), q (edgeWordOf E)=ctr k.val → (fun t => q (eX t)) T=ctr k.val := by
    intro q k h; simp only [hx]; exact h
  by_cases h0 : E.face0<m.faces.length
  · by_cases h1 : E.face1<m.faces.length
    · have r0 := (rel2_getD hf E.face0 h0).1
      have r1 := (rel2_getD hf E.face1 h1).1
      have f0 : MaskAdapter.faceAt m E.face0=m.faces[E.face0] := by
        simp [MaskAdapter.faceAt,List.getD_eq_getElem?_getD,h0]
      have f1 : MaskAdapter.faceAt m E.face1=m.faces[E.face1] := by
        simp [MaskAdapter.faceAt,List.getD_eq_getElem?_getD,h1]
      rw [← hg0,← f0] at r0
      rw [← hg1,← f1] at r1
      have c1 := sel_rep g0 (fun t => q3 (eX t)) T _ E.left0 r0 (hfin q3 E.left0 (by simp [q3,edgeWordOf]))
      have c2 := sel_rep g1 (fun t => q5 (eX t)) T _ E.left1 r1 (hfin q5 E.left1 (by simp [q5,edgeWordOf]))
      have c3 := sel_rep g0 (fun t => q4 (eX t)) T _ E.right0 r0 (hfin q4 E.right0 (by simp [q4,edgeWordOf]))
      have c4 := sel_rep g1 (fun t => q6 (eX t)) T _ E.right1 r1 (hfin q6 E.right1 (by simp [q6,edgeWordOf]))
      simp only [edgeT,andW_spec,eqPt_spec c1 c2,eqPt_spec c3 c4]
      simp only [notW_spec,eqW_spec,hx,hN,firstWord_pair,secondWord_pair,q1,q2,q3,q4,q5,q6,edgeWordOf,hlt,
        ctr_length,List.headD_cons,fin_ne]
      apply congrArg (fun b => [b])
      apply Bool.eq_iff_iff.mpr
      simp [MaskAdapter.EdgeValid,h0,h1]
    · simp only [edgeT,andW_spec]
      simp only [notW_spec,eqW_spec,hx,hN,firstWord_pair,secondWord_pair,q1,q2,q3,q4,q5,q6,edgeWordOf,hlt,
        ctr_length,List.headD_cons,fin_ne]
      apply congrArg (fun b => [b])
      apply Bool.eq_iff_iff.mpr
      simp [MaskAdapter.EdgeValid,h0,h1]
  · simp only [edgeT,andW_spec]
    simp only [notW_spec,eqW_spec,hx,hN,firstWord_pair,secondWord_pair,q1,q2,q3,q4,q5,q6,edgeWordOf,hlt,
      ctr_length,List.headD_cons,fin_ne]
    apply congrArg (fun b => [b])
    apply Bool.eq_iff_iff.mpr
    simp [MaskAdapter.EdgeValid,h0]

/-! ### The check -/

def mFaces (w : Word) : Word := firstWord w
def mEdges (w : Word) : Word := secondWord w

def checkMeshW : Word → Word :=
  andW (fun w => nonemptyWord (mFaces w))
    (andW (fun w => allIdxW (fun t => areaT (tV t)) (pairWords [] (mFaces w)))
      (fun w => allIdxW edgeT (pairWords (pairWords (countW (mFaces w)) (mFaces w)) (mEdges w))))

theorem checkMeshW_polyTime : PolyTime checkMeshW :=
  andW_polyTime _ _ (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime firstWord_polyTime)
    (andW_polyTime _ _ (polyTime_comp (g:=allIdxW (fun t => areaT (tV t)))
      (allIdxW_polyTime _ (qcomp areaT tV areaT_polyTime tV_polyTime)) (pair_const_polyTime _ _ firstWord_polyTime))
      (polyTime_comp (g:=allIdxW edgeT) (allIdxW_polyTime _ edgeT_polyTime)
        (pairWith_polyTime _ _ (pairWith_polyTime _ _ (polyTime_comp (g:=countW) countW_polyTime firstWord_polyTime)
          firstWord_polyTime) secondWord_polyTime)))

theorem rel2_length {R : Word → MaskAdapter.Face → Prop} : ∀{ws : List Word} {fs : List MaskAdapter.Face},
    PairOverlap.Rel2 R ws fs → ws.length=fs.length
  | _, _, PairOverlap.Rel2.nil => rfl
  | _, _, PairOverlap.Rel2.cons _ hrest => by simp [rel2_length hrest]

theorem checkMeshW_spec (m : MaskAdapter.Mesh) (fws : List Word) (hf : PairOverlap.Rel2 RepFace fws m.faces) :
    checkMeshW (pairWords (encodeList fws) (encodeList (m.edges.map edgeWordOf)))=[MaskAdapter.checkMesh m] := by
  have hl := rel2_length hf
  have k1 : nonemptyWord (encodeList fws)=[decide (0<m.faces.length)] := by
    rw [nonemptyWord_spec,← hl]
    cases fws <;> simp [encodeList,pairWords_ne_nil]
  have k2 : allIdxW (fun t => areaT (tV t)) (pairWords [] (encodeList fws))=
      [(List.range m.faces.length).all (fun i => decide (0<(MaskAdapter.faceAt m i).area) &&
        BoundedDevelopmentCertificate.checkArea (MaskAdapter.faceAt m i).triangle (MaskAdapter.faceAt m i).area)] := by
    rw [allIdxW_spec,hl]
    apply congrArg (fun b => [b])
    apply all_range_congr
    intro i hi
    have hfa : MaskAdapter.faceAt m i=m.faces[i] := by simp [MaskAdapter.faceAt,List.getD_eq_getElem?_getD,hi]
    rw [hfa]
    simp only [tV,secondWord_pair]
    rw [areaT_spec _ _ (rel2_getD hf i hi)]
    rfl
  have k3 : allIdxW edgeT (pairWords (pairWords (countW (encodeList fws)) (encodeList fws))
      (encodeList (m.edges.map edgeWordOf)))=
      [(List.range m.edges.length).all (fun e => decide (MaskAdapter.EdgeValid m (MaskAdapter.edgeAt m e)))] := by
    rw [allIdxW_spec,countW_spec,hl,List.length_map]
    apply congrArg (fun b => [b])
    apply all_range_congr
    intro e he
    rw [getD_map_lt _ _ _ he,edgeT_spec m fws hf,edgeAt_eq m e he]
    rfl
  simp only [checkMeshW,andW_spec,mFaces,mEdges,firstWord_pair,secondWord_pair,k1,k2,k3,List.headD_cons]
  simp only [MaskAdapter.checkMesh,Bool.and_assoc]

/-! ### `hparse` -/

theorem faces_of_parsed (bits : Word) (d : BinaryTarget.Data) (hd : BinaryTarget.parse bits=some d)
    (hh : BinaryTarget.hullFacets (BinaryTarget.points d)=some (BinaryTarget.faceLabels d)) :
    ∃fws, faceWordsW (HullPipeline.listsOf bits)=encodeList fws ∧
      PairOverlap.Rel2 RepFace fws (d.faces.map (BinaryTarget.spatialFace (BinaryTarget.points d))) := by
  obtain ⟨ws,rs,hstream,hpts,hF⟩ := HullStreams.streamWord_some bits d hd
  have hlists : HullPipeline.listsOf bits=pairWords (encodeList ws) (encodeList rs) := by
    simp [HullPipeline.listsOf,hstream]
  have hlab : ∀fc, fc∈d.faces → fc.a<(BinaryTarget.points d).length ∧ fc.b<(BinaryTarget.points d).length ∧
      fc.c<(BinaryTarget.points d).length := by
    intro fc hfc
    have hmem : fc.label∈BinaryTarget.faceLabels d := List.mem_map.mpr ⟨fc,hfc,rfl⟩
    simpa [BinaryTarget.FaceCode.label] using hullFacets_bounds _ _ hh _ hmem
  refine ⟨rs.map (fun r => fwOf (pairWords (encodeList ws) r)),?_,faces_rep ws _ hpts hF hlab⟩
  rw [hlists]
  exact cmapW_spec _ _ _ _ (fun r _ => fwOf_length ws r)

/-- The `parseOk` program of `verifier_of_stages`. -/
def parseOkW : Word → Word :=
  andW HullPipeline.hullFromBits (andW (fun b => firstWord (edgeWordsOfBits b))
    (fun b => checkMeshW (pairWords (faceWordsW (HullPipeline.listsOf b)) (secondWord (edgeWordsOfBits b)))))

theorem parseOkW_polyTime : PolyTime parseOkW :=
  andW_polyTime _ _ HullPipeline.hullFromBits_polyTime (andW_polyTime _ _
    (polyTime_comp (g:=firstWord) firstWord_polyTime edgeWordsOfBits_polyTime)
    (polyTime_comp (g:=checkMeshW) checkMeshW_polyTime (pairWith_polyTime _ _
      (polyTime_comp (g:=faceWordsW) faceWordsW_polyTime HullPipeline.listsOf_polyTime)
      (polyTime_comp (g:=secondWord) secondWord_polyTime edgeWordsOfBits_polyTime))))

theorem hparse_discharged : ∀bits : Word,
    (parseOkW bits).headD false=(BinaryTarget.parseMesh bits).isSome := by
  intro bits
  cases hd : BinaryTarget.parse bits with
  | none =>
    have hp : BinaryTarget.parseMesh bits=none := by simp [BinaryTarget.parseMesh,hd]
    simp [parseOkW,andW_spec,HullPipeline.hullFromBits_spec,hd,hp]
  | some d =>
    by_cases hh : BinaryTarget.hullFacets (BinaryTarget.points d)=some (BinaryTarget.faceLabels d)
    · obtain ⟨ts,hts,hval⟩ := HullPipeline.triplesFromBits_parsed bits d hd
      rw [tripleVal_eq] at hval
      cases hes : BinaryTarget.mapPartial (BinaryTarget.makeEdge (BinaryTarget.faceLabels d))
          (BinaryTarget.edgeLabels (BinaryTarget.faceLabels d)) with
      | none =>
        have he : firstWord (edgeWordsOfBits bits)=[false] := by
          simp only [edgeWordsOfBits,hts]
          apply (edgesWord_spec ts).1
          rw [hval]; exact hes
        have hp : BinaryTarget.parseMesh bits=none := by
          cases hpm : BinaryTarget.parseMesh bits with
          | none => rfl
          | some m =>
            obtain ⟨d',es',hd',_,hes',_,_⟩ := parseMesh_some bits m hpm
            rw [hd] at hd'; cases hd'
            rw [hes] at hes'; cases hes'
        simp [parseOkW,andW_spec,he,hp]
      | some es =>
        have he : edgeWordsOfBits bits=pairWords [true] (encodeList (es.map edgeWordOf)) := by
          simp only [edgeWordsOfBits,hts]
          apply (edgesWord_spec ts).2
          rw [hval]; exact hes
        obtain ⟨fws,hfw,hrel⟩ := faces_of_parsed bits d hd hh
        have hsup := BinaryTarget.hullFacets_all_supports _ _ hh
        have hp : BinaryTarget.parseMesh bits=
            if MaskAdapter.checkMesh ⟨d.faces.map (BinaryTarget.spatialFace (BinaryTarget.points d)),es⟩ then
              some ⟨d.faces.map (BinaryTarget.spatialFace (BinaryTarget.points d)),es⟩ else none := by
          simp [BinaryTarget.parseMesh,BinaryTarget.meshFromData,hd,hh,hsup,hes]
        have hc := checkMeshW_spec ⟨d.faces.map (BinaryTarget.spatialFace (BinaryTarget.points d)),es⟩ fws hrel
        simp only [parseOkW,andW_spec,HullPipeline.hullFromBits_parsed bits d hd,hh,he,hfw,firstWord_pair,
          secondWord_pair,hc,hp,decide_true,List.headD_cons,Bool.true_and]
        split <;> simp_all
    · have hp : BinaryTarget.parseMesh bits=none := by
        cases hpm : BinaryTarget.parseMesh bits with
        | none => rfl
        | some m =>
          obtain ⟨d',_,hd',hh',_,_,_⟩ := parseMesh_some bits m hpm
          rw [hd] at hd'; cases hd'
          exact absurd hh' hh
      simp [parseOkW,andW_spec,HullPipeline.hullFromBits_parsed bits d hd,hh,hp]

end ConvexUnfolding.SectionG.MeshCheck
