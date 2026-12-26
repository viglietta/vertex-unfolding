module

public import ConvexUnfolding.Machines.Verifier.EdgeIntegration
public import ConvexUnfolding.Machines.Verifier.PaddedAssembly

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Mesh faces and ordered records: the `hrec` hypothesis of `PaddedAssembly.verifier_of_stages`

Proved here:
* `cmapW`: a registered map over an encoded list with a fixed context word, guarded by a bound
  word, with `cmapW_polyTime` on every input and `cmapW_spec`.
* `faceWordsW`: from `HullPipeline.listsOf bits` (vertex words, face records) to face words
  `pairWords (pairWords pa (pairWords pb pc)) area`, with the points looked up by
  `HullIndexing.lookupWord`. `faces_rep` relates these to `m.faces` with `RepFace`
  (`LayoutPlace.RepSpatial` triangle and a represented area).
* `recOf`, `records_rep`: one record word per visit, in the format `LayoutPlace.recordWord`, for
  `MaskAdapter.orderedRecord`. That is the spatially permuted triangle, the area, and unary
  `List.replicate k true` parent, left and right.
* `recW_polyTime`, and `hrec_discharged`, in exactly the form of the `hrec` hypothesis of
  `PaddedAssembly.verifier_of_stages`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionG.MeshRecords

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionF.SupportingPlaneProgram (Represents RepresentsPoint PointList)
open ConvexUnfolding.SectionG.EdgeWordTools
open ConvexUnfolding.SectionG.EdgeLabelSort (p11 p12 p11_polyTime p12_polyTime tailOne_polyTime)
open ConvexUnfolding.SectionG.EdgeRecords (ctr ctr_length edgeWordOf)
open ConvexUnfolding.SectionG.RouteTraversal (visitWord ordIdx q1 q2 q3 q4 q5 q1_polyTime q2_polyTime
  q3_polyTime q4_polyTime q5_polyTime qcomp traversalW traversalW_spec traversalW_polyTime visitAt_eq)
open ConvexUnfolding.SectionG.RouteCheck (idxW idxW_spec index_zero index_one)
open ConvexUnfolding.SectionG.EdgeIntegration
open ConvexUnfolding.MaskPermutation (Order fin3_cases)

set_option linter.unusedSimpArgs false

/-! ### Copies of a word and a guarded context map -/

def copies : Nat → Word → Word
  | 0, _ => []
  | k+1, c => pairWords c (copies k c)

theorem copies_length (k : Nat) (c : Word) : (copies k c).length=k*(2*c.length+1) := by
  induction k with
  | zero => simp [copies]
  | succ k ih => simp only [copies,Complexity.pairWords_length,ih,Nat.succ_mul]; omega

theorem copies_polyTime (k : Nat) (f : Word → Word) (hf : PolyTime f) : PolyTime (fun w => copies k (f w)) := by
  induction k with
  | zero => exact polyTime_congr (fun w => rfl) RegisteredBooleanWords.emptyWord_polyTime
  | succ k ih => exact pairWith_polyTime _ _ hf ih

def cmIn (w : Word) : Word := pairWords (p11 w) (secondWord w)
def cmData (g : Word → Word) (w : Word) : Word := appendWord (pairWords (p12 w) (pairWords (g (cmIn w)) []))
def cmBound (bnd : Word → Word) (w : Word) : Word := pairWords (bnd (cmIn w)) (p12 w)
def cmStep (g bnd : Word → Word) : Word → Word := pairWith p11 (guardWord (cmData g) (cmBound bnd) p12)

/-- On `pairWords ctx (encodeList xs)`: `encodeList (xs.map (fun x => g (pairWords ctx x)))`,
whenever every output fits its bound word. -/
def cmapW (g bnd : Word → Word) (w : Word) : Word :=
  secondWord (foldWord (cmStep g bnd) (pairWith (fun w => pairWords (firstWord w) []) secondWord w))

theorem cmapW_polyTime (g bnd : Word → Word) (hg : PolyTime g) (hb : PolyTime bnd) (e k d : Nat)
    (hbnd : ∀c x, (bnd (pairWords c x)).length≤e*c.length+k*x.length+d) : PolyTime (cmapW g bnd) := by
  have hin : PolyTime cmIn := pairWith_polyTime _ _ p11_polyTime secondWord_polyTime
  have hs : PolyTime (cmStep g bnd) := pairWith_polyTime _ _ p11_polyTime (guardWord_polyTime _ _ _
    (polyTime_comp (g:=appendWord) appendWord_polyTime (pairWith_polyTime _ _ p12_polyTime
      (tailOne_polyTime _ (polyTime_comp (g:=g) hg hin))))
    (pairWith_polyTime _ _ (polyTime_comp (g:=bnd) hb hin) p12_polyTime) p12_polyTime)
  have hf := foldWord_polyTime_ctx (cmStep g bnd) hs (2*k) (2*e) (2*d+2)
    (fun acc x => by simp [cmStep,pairWith,p11]) (by
      intro acc x
      have h := guardWord_length (cmData g) (cmBound bnd) p12 (pairWords acc x)
      have hp := pair_lengths acc
      have hb' := hbnd (firstWord acc) x
      have m1 : 2*k*x.length=2*(k*x.length) := Nat.mul_assoc _ _ _
      have m2 : 2*e*(firstWord acc).length=2*(e*(firstWord acc).length) := Nat.mul_assoc _ _ _
      simp only [cmBound,cmIn,p11,p12,firstWord_pair,secondWord_pair,Complexity.pairWords_length] at h
      simp only [cmStep,pairWith,p11,firstWord_pair,Complexity.pairWords_length]
      omega)
  exact polyTime_comp (g:=secondWord) secondWord_polyTime (polyTime_comp (g:=foldWord (cmStep g bnd)) hf
    (pairWith_polyTime _ _ (tailOne_polyTime _ firstWord_polyTime) secondWord_polyTime))

theorem cmStep_spec (g bnd : Word → Word) (ctx : Word) (out : List Word) (x : Word)
    (h : (g (pairWords ctx x)).length≤(bnd (pairWords ctx x)).length) :
    cmStep g bnd (pairWords (pairWords ctx (encodeList out)) x)=
      pairWords ctx (encodeList (out++[g (pairWords ctx x)])) := by
  have hd : cmData g (pairWords (pairWords ctx (encodeList out)) x)=encodeList (out++[g (pairWords ctx x)]) := by
    simp [cmData,cmIn,p11,p12,encodeList_snoc]
  have hl : (cmData g (pairWords (pairWords ctx (encodeList out)) x)).length≤
      (cmBound bnd (pairWords (pairWords ctx (encodeList out)) x)).length := by
    rw [hd,encodeList_snoc]
    simp only [cmBound,cmIn,p11,p12,firstWord_pair,secondWord_pair,List.length_append,
      Complexity.pairWords_length,List.length_nil]
    omega
  simp only [cmStep,pairWith,guardWord_eq _ _ _ _ hl,hd]
  simp [p11]

theorem cmFold (g bnd : Word → Word) (ctx : Word) : ∀(xs out : List Word),
    (∀x, x∈xs → (g (pairWords ctx x)).length≤(bnd (pairWords ctx x)).length) →
    xs.foldl (fun a x => cmStep g bnd (pairWords a x)) (pairWords ctx (encodeList out))=
      pairWords ctx (encodeList (out++xs.map (fun x => g (pairWords ctx x))))
  | [], out, _ => by simp
  | x::xs, out, h => by
    rw [List.foldl_cons,cmStep_spec g bnd ctx out x (h x (by simp)),
      cmFold g bnd ctx xs _ (fun y hy => h y (by simp [hy]))]
    simp

theorem cmapW_spec (g bnd : Word → Word) (ctx : Word) (xs : List Word)
    (h : ∀x, x∈xs → (g (pairWords ctx x)).length≤(bnd (pairWords ctx x)).length) :
    cmapW g bnd (pairWords ctx (encodeList xs))=encodeList (xs.map (fun x => g (pairWords ctx x))) := by
  have hf := cmFold g bnd ctx xs [] h
  simp only [cmapW,pairWith,firstWord_pair,secondWord_pair,foldWord_spec]
  rw [show pairWords ctx []=pairWords ctx (encodeList []) from rfl,hf]
  simp

/-! ### Face words -/

theorem getD_len (xs : List Word) (i : Nat) : (xs.getD i []).length≤(encodeList xs).length := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero =>
      change x.length≤(pairWords x (encodeList xs)).length
      simp [Complexity.pairWords_length]; omega
    | succ i =>
      have := ih i
      change (xs.getD i []).length≤(pairWords x (encodeList xs)).length
      simp only [Complexity.pairWords_length]; omega

def lk (sel : Word → Word) (w : Word) : Word := HullIndexing.lookupWord (pairWords (sel (secondWord w)) (firstWord w))

def fwOf (w : Word) : Word :=
  pairWords (pairWords (lk HullScan.recA w) (pairWords (lk HullScan.recB w) (lk HullScan.recC w)))
    (HullScan.recArea (secondWord w))

def bndF (w : Word) : Word := pairWords (secondWord w) (copies 5 (firstWord w))

def faceWordsW : Word → Word := cmapW fwOf bndF

theorem faceWordsW_polyTime : PolyTime faceWordsW := by
  have hlk : ∀sel : Word → Word, PolyTime sel → PolyTime (lk sel) := fun sel hs =>
    polyTime_comp (g:=HullIndexing.lookupWord) HullIndexing.lookupWord_polyTime
      (pairWith_polyTime _ _ (polyTime_comp (g:=sel) hs secondWord_polyTime) firstWord_polyTime)
  have hf : PolyTime fwOf := pairWith_polyTime _ _
    (pairWith_polyTime _ _ (hlk _ HullScan.recA_polyTime) (pairWith_polyTime _ _ (hlk _ HullScan.recB_polyTime)
      (hlk _ HullScan.recC_polyTime)))
    (polyTime_comp (g:=HullScan.recArea) HullScan.recArea_polyTime secondWord_polyTime)
  have hb : PolyTime bndF := pairWith_polyTime _ _ secondWord_polyTime (copies_polyTime 5 _ firstWord_polyTime)
  exact cmapW_polyTime fwOf bndF hf hb 10 2 6 (by
    intro c x
    simp only [bndF,firstWord_pair,secondWord_pair,Complexity.pairWords_length,copies_length]
    omega)

theorem fwOf_length (ws : List Word) (r : Word) :
    (fwOf (pairWords (encodeList ws) r)).length≤(bndF (pairWords (encodeList ws) r)).length := by
  have h1 := getD_len ws (value (HullScan.recA r))
  have h2 := getD_len ws (value (HullScan.recB r))
  have h3 := getD_len ws (value (HullScan.recC r))
  have h4 : (HullScan.recArea r).length≤r.length := by
    simp only [HullScan.recArea]
    exact Nat.le_trans (secondWord_length_le _) (Nat.le_trans (secondWord_length_le _) (secondWord_length_le _))
  simp only [fwOf,bndF,lk,firstWord_pair,secondWord_pair,HullIndexing.lookupWord_spec,
    Complexity.pairWords_length,copies_length]
  omega

/-- A face word represents a mesh face. -/
def RepFace (w : Word) (F : MaskAdapter.Face) : Prop :=
  LayoutPlace.RepSpatial (firstWord w) F.triangle ∧ Represents (secondWord w) F.area

theorem fwOf_rep (ws : List Word) (vs : List RationalArea.Q3) (hvs : PointList ws vs) (r : Word)
    (fc : BinaryTarget.FaceCode) (hr : HullScan.RepresentsFace r fc)
    (ha : fc.a<vs.length) (hb : fc.b<vs.length) (hc : fc.c<vs.length) :
    RepFace (fwOf (pairWords (encodeList ws) r)) (BinaryTarget.spatialFace vs fc) := by
  obtain ⟨⟨la,lb,lc⟩,harea⟩ := hr
  simp only [BinaryTarget.FaceCode.label] at la lb lc
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · have := HullIndexing.lookupWord_point ws vs hvs (HullScan.recA r) (by rw [la]; exact ha)
    simpa [fwOf,lk,BinaryTarget.spatialFace,la] using this
  · have := HullIndexing.lookupWord_point ws vs hvs (HullScan.recB r) (by rw [lb]; exact hb)
    simpa [fwOf,lk,BinaryTarget.spatialFace,lb] using this
  · have := HullIndexing.lookupWord_point ws vs hvs (HullScan.recC r) (by rw [lc]; exact hc)
    simpa [fwOf,lk,BinaryTarget.spatialFace,lc] using this
  · simpa [fwOf,BinaryTarget.spatialFace] using harea

theorem faces_rep (ws : List Word) (vs : List RationalArea.Q3) (hvs : PointList ws vs) :
    ∀{rs : List Word} {fcs : List BinaryTarget.FaceCode}, HullScan.FaceList rs fcs →
      (∀fc, fc∈fcs → fc.a<vs.length ∧ fc.b<vs.length ∧ fc.c<vs.length) →
      PairOverlap.Rel2 RepFace (rs.map (fun r => fwOf (pairWords (encodeList ws) r)))
        (fcs.map (BinaryTarget.spatialFace vs)) := by
  intro rs fcs hF hb
  induction hF with
  | nil => exact PairOverlap.Rel2.nil
  | @cons r rs' fc fcs' hr _ ih =>
    obtain ⟨h1,h2,h3⟩ := hb fc (by simp)
    exact PairOverlap.Rel2.cons (fwOf_rep ws vs hvs r fc hr h1 h2 h3) (ih (fun f hf => hb f (by simp [hf])))

/-! ### Record words -/

def fwLook (w : Word) : Word := nthWord (pairWords (firstWord w) (q1 (secondWord w)))
def triOf (w : Word) : Word := firstWord (fwLook w)

/-- Select field `|c|` (0, 1 or 2) of a three-point word. -/
def sel (T C : Word → Word) : Word → Word :=
  condWord (fun w => nonemptyWord (C w))
    (condWord (fun w => nonemptyWord (RegisteredWordViews.tailWord (C w)))
      (fun w => secondWord (secondWord (T w))) (fun w => firstWord (secondWord (T w))))
    (fun w => firstWord (T w))

theorem sel_polyTime (T C : Word → Word) (hT : PolyTime T) (hC : PolyTime C) : PolyTime (sel T C) :=
  condWord_polyTime _ _ _ (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime hC)
    (condWord_polyTime _ _ _ (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime
      (polyTime_comp (g:=RegisteredWordViews.tailWord) RegisteredWordViews.tailWord_polyTime hC))
      (qcomp _ T (secondWord_polyTime.comp secondWord_polyTime) hT) (qcomp _ T q2_polyTime hT))
    (qcomp _ T firstWord_polyTime hT)

theorem sel_length (T C : Word → Word) (w : Word) : (sel T C w).length≤(T w).length := by
  have a1 := firstWord_length_le (T w)
  have a2 := secondWord_length_le (T w)
  have a3 := firstWord_length_le (secondWord (T w))
  have a4 := secondWord_length_le (secondWord (T w))
  simp only [sel,condWord_spec]
  split
  · split <;> omega
  · omega

theorem sel_rep (T C : Word → Word) (w : Word) (s : SpatialDevelopmentCertificate.SpatialTriangle)
    (j : Fin 3) (hT : LayoutPlace.RepSpatial (T w) s) (hC : C w=ctr j.val) :
    RepresentsPoint (sel T C w) (ConnectedDevelopment.spatialCorner s j) := by
  obtain ⟨ha,hb,hc⟩ := hT
  rcases fin3_cases j with rfl | rfl | rfl
  · simpa [sel,condWord_spec,hC,nonemptyWord_spec,ctr,ConnectedDevelopment.spatialCorner] using ha
  · simpa [sel,condWord_spec,hC,nonemptyWord_spec,ctr,RegisteredWordViews.tailWord,
      ConnectedDevelopment.spatialCorner] using hb
  · simpa [sel,condWord_spec,hC,nonemptyWord_spec,ctr,RegisteredWordViews.tailWord,
      ConnectedDevelopment.spatialCorner] using hc

def corner (i : Fin 3) : Word → Word := sel triOf (fun w => idxW (pairWords (q2 (secondWord w)) (ctr i.val)))

/-- `List.replicate |w| true`. -/
def trueStep (s : Word) : Word := appendWord (pairWords [true] s)
def toTrue (w : Word) : Word := iterateWord trueStep (pairWords [] w)

theorem iter_trueStep (k : Nat) (s : Word) : iter trueStep k s=List.replicate k true++s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [iter_succ,ih]; simp [trueStep,List.replicate_succ']

theorem toTrue_spec (w : Word) : toTrue w=List.replicate w.length true := by
  simp [toTrue,iter_trueStep]

theorem toTrue_polyTime : PolyTime toTrue := by
  have hs : PolyTime trueStep :=
    polyTime_comp (g:=appendWord) appendWord_polyTime (pair_const_polyTime _ _ polyTime_id)
  exact polyTime_comp (g:=iterateWord trueStep)
    (iterateWord_polyTime_of_additive trueStep hs 1 (fun a => by simp [trueStep]))
    (pair_const_polyTime _ _ polyTime_id)

def recOf (w : Word) : Word :=
  LayoutPlace.recordWord (pairWords (corner 0 w) (pairWords (corner 1 w) (corner 2 w)))
    (secondWord (fwLook w)) (toTrue (q3 (secondWord w))) (toTrue (q4 (secondWord w))) (toTrue (q5 (secondWord w)))

def bndR (w : Word) : Word :=
  pairWords (secondWord w) (pairWords (secondWord w) (pairWords (secondWord w) (copies 6 (firstWord w))))

theorem recOf_polyTime : PolyTime recOf := by
  have hfw : PolyTime fwLook := polyTime_comp (g:=nthWord) nthWord_polyTime
    (pairWith_polyTime _ _ firstWord_polyTime (qcomp q1 _ q1_polyTime secondWord_polyTime))
  have htri : PolyTime triOf := polyTime_comp (g:=firstWord) firstWord_polyTime hfw
  have hc : ∀i : Fin 3, PolyTime (corner i) := fun i => sel_polyTime _ _ htri
    (polyTime_comp (g:=idxW) (RouteTraversal.tableW_polyTime _) (pairWith_polyTime _ _
      (qcomp q2 _ q2_polyTime secondWord_polyTime) (constWord_polyTime _)))
  have ht : ∀q : Word → Word, PolyTime q → PolyTime (fun w => toTrue (q (secondWord w))) := fun q hq =>
    polyTime_comp (g:=toTrue) toTrue_polyTime (qcomp q _ hq secondWord_polyTime)
  exact pairWith_polyTime _ _ (pairWith_polyTime _ _ (hc 0) (pairWith_polyTime _ _ (hc 1) (hc 2)))
    (pairWith_polyTime _ _ (polyTime_comp (g:=secondWord) secondWord_polyTime hfw)
      (pairWith_polyTime _ _ (ht q3 q3_polyTime) (pairWith_polyTime _ _ (ht q4 q4_polyTime) (ht q5 q5_polyTime))))

theorem nth_le (c i : Word) : (nthWord (pairWords c i)).length≤c.length := by
  have h : ∀k a, (iter secondWord k a).length≤a.length := by
    intro k
    induction k with
    | zero => intro a; exact Nat.le_refl _
    | succ k ih => intro a; rw [iter_succ]; exact Nat.le_trans (ih _) (secondWord_length_le a)
  simp only [nthWord,dropWord,iterateWord_pair]
  exact Nat.le_trans (firstWord_length_le _) (h _ _)

theorem recOf_length (w : Word) : (recOf w).length≤(bndR w).length := by
  have hF : (fwLook w).length≤(firstWord w).length := nth_le _ _
  have hT : (triOf w).length≤(firstWord w).length := Nat.le_trans (firstWord_length_le _) hF
  have hA : (secondWord (fwLook w)).length≤(firstWord w).length := Nat.le_trans (secondWord_length_le _) hF
  have c0 := sel_length triOf (fun w => idxW (pairWords (q2 (secondWord w)) (ctr (0 : Fin 3).val))) w
  have c1 := sel_length triOf (fun w => idxW (pairWords (q2 (secondWord w)) (ctr (1 : Fin 3).val))) w
  have c2 := sel_length triOf (fun w => idxW (pairWords (q2 (secondWord w)) (ctr (2 : Fin 3).val))) w
  have v3 : (q3 (secondWord w)).length≤(secondWord w).length := by
    simp only [q3]; exact Nat.le_trans (firstWord_length_le _)
      (Nat.le_trans (secondWord_length_le _) (secondWord_length_le _))
  have v4 : (q4 (secondWord w)).length≤(secondWord w).length := by
    simp only [q4]; exact Nat.le_trans (firstWord_length_le _)
      (Nat.le_trans (secondWord_length_le _) (Nat.le_trans (secondWord_length_le _) (secondWord_length_le _)))
  have v5 : (q5 (secondWord w)).length≤(secondWord w).length := by
    simp only [q5]; exact Nat.le_trans (firstWord_length_le _)
      (Nat.le_trans (secondWord_length_le _) (Nat.le_trans (secondWord_length_le _)
        (Nat.le_trans (secondWord_length_le _) (secondWord_length_le _))))
  simp only [recOf,corner,bndR,LayoutPlace.recordWord,Complexity.pairWords_length,toTrue_spec,
    List.length_replicate,copies_length] at *
  omega

def recWordsW : Word → Word := cmapW recOf bndR

theorem recWordsW_polyTime : PolyTime recWordsW :=
  cmapW_polyTime recOf bndR recOf_polyTime
    (pairWith_polyTime _ _ secondWord_polyTime (pairWith_polyTime _ _ secondWord_polyTime
      (pairWith_polyTime _ _ secondWord_polyTime (copies_polyTime 6 _ firstWord_polyTime)))) 12 6 9 (by
    intro c x
    simp only [bndR,firstWord_pair,secondWord_pair,Complexity.pairWords_length,copies_length]
    omega)

theorem rel2_getD {R : Word → MaskAdapter.Face → Prop} : ∀{ws : List Word} {fs : List MaskAdapter.Face},
    PairOverlap.Rel2 R ws fs → ∀i (h : i<fs.length), R (ws.getD i []) fs[i]
  | _, _, PairOverlap.Rel2.nil, i, h => by simp at h
  | _, _, PairOverlap.Rel2.cons hr hrest, i, h => by
    cases i with
    | zero => simpa using hr
    | succ i => simpa using rel2_getD hrest i (by simpa using h)

theorem index_two (o : Order) : o.index 2=o.third := by simp [Order.index]

theorem recOf_rep (m : MaskAdapter.Mesh) (fws : List Word) (hf : PairOverlap.Rel2 RepFace fws m.faces)
    (v : MaskAdapter.Visit) (hs : v.source<m.faces.length) :
    LayoutPlace.RepRecord (recOf (pairWords (encodeList fws) (visitWord v))) (MaskAdapter.orderedRecord m v) := by
  have hface : MaskAdapter.faceAt m v.source=m.faces[v.source] := by
    simp [MaskAdapter.faceAt,List.getD_eq_getElem?_getD,hs]
  have hfw : fwLook (pairWords (encodeList fws) (visitWord v))=fws.getD v.source [] := by
    simp [fwLook,q1,visitWord,nthWord_spec]
  have hrep := rel2_getD hf v.source hs
  rw [← hfw,← hface] at hrep
  obtain ⟨htri,harea⟩ := hrep
  have hT : triOf (pairWords (encodeList fws) (visitWord v))=firstWord (fwLook (pairWords (encodeList fws) (visitWord v))) := rfl
  have hcorner : ∀i : Fin 3, RepresentsPoint (corner i (pairWords (encodeList fws) (visitWord v)))
      (ConnectedDevelopment.spatialCorner (MaskAdapter.faceAt m v.source).triangle (v.order.index i)) := by
    intro i
    apply sel_rep _ _ _ _ _ (by rw [hT]; exact htri)
    simp only [secondWord_pair,q2,visitWord,firstWord_pair,idxW_spec]
  have hspat : LayoutPlace.RepSpatial (pairWords (corner 0 (pairWords (encodeList fws) (visitWord v)))
      (pairWords (corner 1 (pairWords (encodeList fws) (visitWord v))) (corner 2 (pairWords (encodeList fws) (visitWord v)))))
      (MaskAdapter.orderedRecord m v).triangle := by
    have h0 := hcorner 0
    have h1 := hcorner 1
    have h2 := hcorner 2
    rw [index_zero] at h0
    rw [index_one] at h1
    rw [index_two] at h2
    simpa [LayoutPlace.RepSpatial,MaskAdapter.orderedRecord,MaskPermutation.spatial] using And.intro h0 (And.intro h1 h2)
  have h := LayoutPlace.recordWord_rep _ _ (MaskAdapter.orderedRecord m v) hspat (by
    simpa [MaskAdapter.orderedRecord] using harea)
  simpa [recOf,toTrue_spec,q3,q4,q5,visitWord,MaskAdapter.orderedRecord] using h

theorem records_rep (m : MaskAdapter.Mesh) (fws : List Word) (hf : PairOverlap.Rel2 RepFace fws m.faces) :
    ∀r : List MaskAdapter.Visit, (∀v, v∈r → v.source<m.faces.length) →
      PairOverlap.Rel2 LayoutPlace.RepRecord (r.map (fun v => recOf (pairWords (encodeList fws) (visitWord v))))
        (MaskAdapter.records m r)
  | [], _ => PairOverlap.Rel2.nil
  | v::r, h => by
    simp only [List.map_cons,MaskAdapter.records]
    exact PairOverlap.Rel2.cons (recOf_rep m fws hf v (h v (by simp)))
      (records_rep m fws hf r (fun u hu => h u (by simp [hu])))

/-! ### `hrec` -/

theorem hullFacets_bounds (vs : List RationalArea.Q3) (fs : List BinaryTarget.FacetLabel)
    (h : BinaryTarget.hullFacets vs=some fs) :
    ∀f, f∈fs → f.a<vs.length ∧ f.b<vs.length ∧ f.c<vs.length := by
  unfold BinaryTarget.hullFacets at h
  split at h
  · dsimp only at h
    split at h
    · injection h with h
      subst h
      intro f hf
      obtain ⟨hf1,_⟩ := List.mem_filter.mp hf
      have := (BinaryTarget.mem_candidates _ _).mp hf1
      omega
    · simp at h
  · simp at h

/-- The `recW` program of `verifier_of_stages`, on `pairWords bits mask`. -/
def recW (w : Word) : Word :=
  recWordsW (pairWords (faceWordsW (HullPipeline.listsOf (firstWord w)))
    (traversalW (pairWords (faceCtrW (firstWord w)) (pairWords (secondWord (edgeWordsOfBits (firstWord w)))
      (secondWord w)))))

theorem recW_polyTime : PolyTime recW :=
  polyTime_comp (g:=recWordsW) recWordsW_polyTime (pairWith_polyTime _ _
    (polyTime_comp (g:=faceWordsW) faceWordsW_polyTime
      (polyTime_comp (g:=HullPipeline.listsOf) HullPipeline.listsOf_polyTime firstWord_polyTime))
    (polyTime_comp (g:=traversalW) traversalW_polyTime (pairWith_polyTime _ _
      (polyTime_comp (g:=faceCtrW) faceCtrW_polyTime firstWord_polyTime)
      (pairWith_polyTime _ _ (polyTime_comp (g:=fun b => secondWord (edgeWordsOfBits b))
        (polyTime_comp (g:=secondWord) secondWord_polyTime edgeWordsOfBits_polyTime) firstWord_polyTime)
        secondWord_polyTime))))

theorem hrec_discharged : ∀(bits : Word) (m : MaskAdapter.Mesh) (mask : Word), BinaryTarget.parseMesh bits=some m →
    (MaskAdapter.checkMesh m && MaskAdapter.checkRoute m mask (MaskAdapter.traversal m mask))=true →
      ∃ws, recW (pairWords bits mask)=encodeList ws ∧
        PairOverlap.Rel2 LayoutPlace.RepRecord ws (MaskAdapter.records m (MaskAdapter.traversal m mask)) := by
  intro bits m mask h hc
  obtain ⟨d,es,hd,hhull,_,hm,_⟩ := parseMesh_some bits m h
  obtain ⟨ws,rs,hstream,hpts,hF⟩ := HullStreams.streamWord_some bits d hd
  have hlists : HullPipeline.listsOf bits=pairWords (encodeList ws) (encodeList rs) := by
    simp [HullPipeline.listsOf,hstream]
  have hlab : ∀fc, fc∈d.faces → fc.a<(BinaryTarget.points d).length ∧ fc.b<(BinaryTarget.points d).length ∧
      fc.c<(BinaryTarget.points d).length := by
    intro fc hfc
    have hmem : fc.label∈BinaryTarget.faceLabels d := List.mem_map.mpr ⟨fc,hfc,rfl⟩
    simpa [BinaryTarget.FaceCode.label] using hullFacets_bounds _ _ hhull _ hmem
  have hfaces : faceWordsW (HullPipeline.listsOf bits)=
      encodeList (rs.map (fun r => fwOf (pairWords (encodeList ws) r))) := by
    rw [hlists]
    exact cmapW_spec _ _ _ _ (fun r _ => fwOf_length ws r)
  have hrel : PairOverlap.Rel2 RepFace (rs.map (fun r => fwOf (pairWords (encodeList ws) r))) m.faces := by
    rw [hm]
    exact faces_rep ws _ hpts hF hlab
  have hcnt : faceCtrW bits=ctr m.faces.length := by
    rw [faceCtrW_parsed bits d hd,hm]; simp
  have htr : traversalW (pairWords (faceCtrW bits) (pairWords (secondWord (edgeWordsOfBits bits)) mask))=
      encodeList ((MaskAdapter.traversal m mask).map visitWord) := by
    rw [hcnt,edges_of_parseMesh bits m h,secondWord_pair]
    exact traversalW_spec m mask
  have hroute : MaskAdapter.checkRoute m mask (MaskAdapter.traversal m mask)=true := by
    simp only [Bool.and_eq_true] at hc; exact hc.2
  have hvalid := (MaskAdapter.checkRoute_correct m mask _).mp hroute
  have hsrc : ∀v, v∈MaskAdapter.traversal m mask → v.source<m.faces.length := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hv
    have := (hvalid.2.2.2.2.2.2.1 i hi).1
    rwa [visitAt_eq _ i hi] at this
  generalize hfws : rs.map (fun r => fwOf (pairWords (encodeList ws) r))=fws at hfaces hrel
  refine ⟨(MaskAdapter.traversal m mask).map (fun v => recOf (pairWords (encodeList fws) (visitWord v))),?_,
    records_rep m fws hrel _ hsrc⟩
  simp only [recW,firstWord_pair,secondWord_pair,hfaces,htr,recWordsW]
  rw [cmapW_spec _ _ _ _ (fun x _ => recOf_length _),List.map_map]
  rfl

end ConvexUnfolding.SectionG.MeshRecords
