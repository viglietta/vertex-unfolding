module

public import ConvexUnfolding.Machines.Verifier.StreamTools
public import ConvexUnfolding.Machines.Verifier.HullScan
public import ConvexUnfolding.Machines.RegisteredBinaryGamma
public import ConvexUnfolding.Machines.ParsedPointProgram

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# One CUN vertex record and one CUN face record (verifier stage 2)

Two registered record transducers in the `StreamTools` record format
`pairWords [tag] (pairWords item suffix)`, applied to an original CUN suffix:

* `vertexRec` is the inherited `ParsedPointProgram.pointRecordWord`; its item
  is a point word.
* `faceRec` threads the registered Elias-gamma decoder
  `BinaryGamma.wordFunction` three times and the rational adapter
  once; its item is `HullScan.faceRecord a b c area` with binary labels.

For each: an all-input linear length bound, the suffix never grows, and exact
agreement with the original `BinaryTarget.parseVertex`/`parseFace`: on
success the tag is true, the suffix is the original suffix and the item
represents the original record (`RepresentsPoint _ v.point`, resp.
`RepresentsFace`); on failure the tag is false.
-/

@[expose] public section
namespace ConvexUnfolding.SectionG.StreamRecords

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionE.SignedRationalNormalization (encode signedValue)
open ConvexUnfolding.SectionE.RationalParserArithmetic
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.SupportingPlaneProgram
open ConvexUnfolding.SectionF.ParsedPointProgram
open ConvexUnfolding.SectionG.HullIndexing
open ConvexUnfolding.SectionG.HullScanTools
open ConvexUnfolding.SectionG.StreamTools
open ConvexUnfolding.SectionG.HullScan

/-! ### The rational adapter on all inputs -/

theorem rat_lift (s : Complexity.Word) (x : BinaryTarget.RationalCode) (t : Complexity.Word)
    (h : BinaryTarget.parseRat s=some (x,t)) :
    ∃q, BinaryRational.parse s=some (q,t) ∧ q.numeric=x := by
  have hn := BinaryRational.parse_numeric s
  rw [h] at hn
  cases hp : BinaryRational.parse s with
  | none => rw [hp] at hn; simp at hn
  | some p =>
    rcases p with ⟨q,t'⟩
    rw [hp] at hn
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at hn
    exact ⟨q,by rw [hn.2],hn.1⟩

theorem arith_suffix_le (s : Complexity.Word) :
    (suffixOf (arithmeticRecordWord s)).length≤s.length := by
  cases hp : BinaryRational.parse s with
  | none => rw [arithmeticRecordWord_failure s hp]; simp [suffixOf]
  | some p =>
    rcases p with ⟨q,t⟩
    have hs := (BinaryRational.parse_some s q t hp).2.2.2.2
    rw [arithmeticRecordWord_success s q t hp]
    simp [suffixOf]
    omega

theorem scalarOf_le (r : Complexity.Word) : (scalarOf r).length≤r.length :=
  Nat.le_trans (firstWord_length_le _) (secondWord_length_le r)

theorem arith_tag_false (s : Complexity.Word) (h : BinaryRational.parse s=none) :
    (tagOf (arithmeticRecordWord s)).headD false=false := by
  rw [arithmeticRecordWord_failure s h]; simp [tagOf]

/-! ### Vertex records -/

def vertexRec : Complexity.Word → Complexity.Word := pointRecordWord

theorem vertexRec_polyTime : PolyTime vertexRec := pointRecordWord_polyTime

theorem vertexRec_suffix (s : Complexity.Word) : (suffixOfR (vertexRec s)).length≤s.length := by
  have h1 := arith_suffix_le s
  have h2 := arith_suffix_le (suffixOf (record1 s))
  have h3 := arith_suffix_le (suffixOf (record2 s))
  simp only [vertexRec,pointRecordWord,suffixOfR,pairWith,secondWord_pair,pointSuffix,record3,
    record2,record1] at h1 h2 h3 ⊢
  omega

theorem vertexRec_length (s : Complexity.Word) : (vertexRec s).length≤100*s.length+300 := by
  have h1 := arith_suffix_le s
  have h2 := arith_suffix_le (suffixOf (record1 s))
  have h3 := arith_suffix_le (suffixOf (record2 s))
  have l1 := arithmeticRecordWord_length s
  have l2 := arithmeticRecordWord_length (suffixOf (record1 s))
  have l3 := arithmeticRecordWord_length (suffixOf (record2 s))
  have c1 := scalarOf_le (record1 s)
  have c2 := scalarOf_le (record2 s)
  have c3 := scalarOf_le (record3 s)
  simp only [record1,record2,record3] at h1 h2 h3 l1 l2 l3 c1 c2 c3
  simp only [vertexRec,pointRecordWord,pairWith,pointTag,combine_spec,pointWord,pointSuffix,
    record1,record2,record3,Complexity.pairWords_length,List.length_cons,List.length_nil]
  omega

theorem vertexRec_ok (s : Complexity.Word) (v : BinaryTarget.VertexCode) (t : Complexity.Word)
    (h : BinaryTarget.parseVertex s=some (v,t)) :
    tagOfR (vertexRec s)=[true] ∧ suffixOfR (vertexRec s)=t ∧
      RepresentsPoint (itemOfR (vertexRec s)) v.point := by
  unfold BinaryTarget.parseVertex at h
  obtain ⟨⟨x,s1⟩,hx,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨y,s2⟩,hy,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨z,s3⟩,hz,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.some.injEq,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  obtain ⟨q1,h1,e1⟩ := rat_lift s x s1 hx
  obtain ⟨q2,h2,e2⟩ := rat_lift s1 y s2 hy
  obtain ⟨q3,h3,e3⟩ := rat_lift s2 z s3 hz
  obtain ⟨hw,hp⟩ := pointRecordWord_success s q1 q2 q3 s1 s2 s3 h1 h2 h3
  subst e1 e2 e3
  refine ⟨by simp [vertexRec,tagOfR,hw],by simp [vertexRec,suffixOfR,hw],?_⟩
  simpa [vertexRec,itemOfR,hw,BinaryTarget.VertexCode.point] using hp

theorem vertexRec_fail (s : Complexity.Word) (h : BinaryTarget.parseVertex s=none) :
    (tagOfR (vertexRec s)).headD false=false := by
  have ht := pointTag_spec s
  simp only [vertexRec,tagOfR,pointRecordWord,pairWith,firstWord_pair,ht,List.headD_cons]
  cases h1 : BinaryRational.parse s with
  | none => simp
  | some p1 =>
    rcases p1 with ⟨q1,t1⟩
    have e1 : suffixOf (record1 s)=t1 := by
      simp [record1,arithmeticRecordWord_success s q1 t1 h1,suffixOf]
    have r1 := (BinaryRational.parse_some s q1 t1 h1).1
    cases h2 : BinaryRational.parse t1 with
    | none => simp [e1,h2]
    | some p2 =>
      rcases p2 with ⟨q2,t2⟩
      have e2 : suffixOf (record2 s)=t2 := by
        show suffixOf (arithmeticRecordWord (suffixOf (record1 s)))=t2
        rw [e1,arithmeticRecordWord_success t1 q2 t2 h2]
        simp [suffixOf]
      have r2 := (BinaryRational.parse_some t1 q2 t2 h2).1
      cases h3 : BinaryRational.parse t2 with
      | none => simp [e1,e2,h3]
      | some p3 =>
        rcases p3 with ⟨q3,t3⟩
        have r3 := (BinaryRational.parse_some t2 q3 t3 h3).1
        simp [BinaryTarget.parseVertex,r1,r2,r3] at h

/-! ### Face records -/

def gTag (n : Complexity.Word) := RegisteredWordViews.headWord n
def gVal (n : Complexity.Word) := firstWord (RegisteredWordViews.tailWord n)
def gRest (n : Complexity.Word) := secondWord (RegisteredWordViews.tailWord n)

theorem gTag_polyTime : PolyTime gTag := RegisteredWordViews.headWord_polyTime
theorem gVal_polyTime : PolyTime gVal := firstWord_polyTime.comp RegisteredWordViews.tailWord_polyTime
theorem gRest_polyTime : PolyTime gRest := secondWord_polyTime.comp RegisteredWordViews.tailWord_polyTime

theorem gamma_length (s : Complexity.Word) :
    (BinaryGamma.wordFunction s).length≤2*s.length+2 ∧ (gRest (BinaryGamma.wordFunction s)).length≤s.length := by
  cases hd : BinaryGamma.decode s with
  | none => simp [BinaryGamma.wordFunction,hd,gRest,RegisteredWordViews.tailWord,
      (projections_malformed [] rfl).2]
  | some p =>
    rcases p with ⟨v,t⟩
    have hs := (BinaryGamma.decode_some s v t hd).2.2
    simp only [BinaryGamma.wordFunction,hd,gRest,RegisteredWordViews.tailWord,List.tail_cons,
      secondWord_pair,List.length_cons,Complexity.pairWords_length]
    omega

theorem gamma_ok (s : Complexity.Word) (n : Nat) (t : Complexity.Word)
    (h : BinaryTarget.parseNat s=some (n,t)) :
    gTag (BinaryGamma.wordFunction s)=[true] ∧ value (gVal (BinaryGamma.wordFunction s))=n ∧
      gRest (BinaryGamma.wordFunction s)=t := by
  obtain ⟨v,hw,hv,_,_⟩ := BinaryGamma.wordFunction_decodes s n t h
  simp [hw,gTag,gVal,gRest,RegisteredWordViews.headWord_spec,RegisteredWordViews.tailWord,hv]

theorem gamma_fail (s : Complexity.Word) (h : BinaryTarget.parseNat s=none) :
    gTag (BinaryGamma.wordFunction s)=[false] := by
  rw [(BinaryGamma.wordFunction_failure_iff s).mpr h]
  simp [gTag,RegisteredWordViews.headWord_spec]

def fc1 (s : Complexity.Word) := BinaryGamma.wordFunction s
def fc2 (s : Complexity.Word) := BinaryGamma.wordFunction (gRest (fc1 s))
def fc3 (s : Complexity.Word) := BinaryGamma.wordFunction (gRest (fc2 s))
def fcq (s : Complexity.Word) := arithmeticRecordWord (gRest (fc3 s))

def faceTag : Complexity.Word → Complexity.Word :=
  combine (· && ·) (fun s => gTag (fc1 s)) (combine (· && ·) (fun s => gTag (fc2 s))
    (combine (· && ·) (fun s => gTag (fc3 s)) (fun s => tagOf (fcq s))))
def faceItem (s : Complexity.Word) : Complexity.Word :=
  faceRecord (gVal (fc1 s)) (gVal (fc2 s)) (gVal (fc3 s)) (scalarOf (fcq s))
def faceSuffix (s : Complexity.Word) := suffixOf (fcq s)
def faceRec : Complexity.Word → Complexity.Word := pairWith faceTag (pairWith faceItem faceSuffix)

theorem faceRec_polyTime : PolyTime faceRec := by
  have g := BinaryGamma.wordFunction_polyTime
  have h1 : PolyTime fc1 := g
  have h2 : PolyTime fc2 := polyTime_comp (g:=BinaryGamma.wordFunction) g
    (polyTime_comp (g:=gRest) gRest_polyTime h1)
  have h3 : PolyTime fc3 := polyTime_comp (g:=BinaryGamma.wordFunction) g
    (polyTime_comp (g:=gRest) gRest_polyTime h2)
  have hq : PolyTime fcq := polyTime_comp (g:=arithmeticRecordWord) arithmeticRecordWord_polyTime
    (polyTime_comp (g:=gRest) gRest_polyTime h3)
  have hT : PolyTime faceTag :=
    combine_polyTime _ _ _ (polyTime_comp (g:=gTag) gTag_polyTime h1)
      (combine_polyTime _ _ _ (polyTime_comp (g:=gTag) gTag_polyTime h2)
        (combine_polyTime _ _ _ (polyTime_comp (g:=gTag) gTag_polyTime h3)
          (polyTime_comp (g:=tagOf) tagOf_polyTime hq)))
  have hI : PolyTime faceItem :=
    pairWith_polyTime _ _ (polyTime_comp (g:=gVal) gVal_polyTime h1)
      (pairWith_polyTime _ _ (polyTime_comp (g:=gVal) gVal_polyTime h2)
        (pairWith_polyTime _ _ (polyTime_comp (g:=gVal) gVal_polyTime h3)
          (polyTime_comp (g:=scalarOf) scalarOf_polyTime hq)))
  have hS : PolyTime faceSuffix := polyTime_comp (g:=suffixOf) suffixOf_polyTime hq
  exact pairWith_polyTime _ _ hT (pairWith_polyTime _ _ hI hS)

theorem gVal_le (n : Complexity.Word) : (gVal n).length≤n.length := by
  have := firstWord_length_le (RegisteredWordViews.tailWord n)
  have : (RegisteredWordViews.tailWord n).length≤n.length := by
    cases n <;> simp [RegisteredWordViews.tailWord]
  simp only [gVal]; omega

theorem faceRec_suffix (s : Complexity.Word) : (suffixOfR (faceRec s)).length≤s.length := by
  have a1 := (gamma_length s).2
  have a2 := (gamma_length (gRest (fc1 s))).2
  have a3 := (gamma_length (gRest (fc2 s))).2
  have a4 := arith_suffix_le (gRest (fc3 s))
  simp only [fc1,fc2,fc3] at a1 a2 a3 a4
  simp only [faceRec,suffixOfR,pairWith,secondWord_pair,faceSuffix,fcq,fc3,fc2,fc1]
  omega

theorem faceRec_length (s : Complexity.Word) : (faceRec s).length≤100*s.length+300 := by
  have a1 := gamma_length s
  have a2 := gamma_length (gRest (fc1 s))
  have a3 := gamma_length (gRest (fc2 s))
  have a4 := arith_suffix_le (gRest (fc3 s))
  have l4 := arithmeticRecordWord_length (gRest (fc3 s))
  have v1 := gVal_le (fc1 s)
  have v2 := gVal_le (fc2 s)
  have v3 := gVal_le (fc3 s)
  have c4 := scalarOf_le (fcq s)
  simp only [fc1,fc2,fc3,fcq] at a1 a2 a3 a4 l4 v1 v2 v3 c4
  simp only [faceRec,pairWith,faceTag,combine_spec,faceItem,faceRecord,faceSuffix,fcq,fc3,fc2,fc1,
    Complexity.pairWords_length,List.length_cons,List.length_nil]
  omega

theorem faceRec_ok (s : Complexity.Word) (fc : BinaryTarget.FaceCode) (t : Complexity.Word)
    (h : BinaryTarget.parseFace s=some (fc,t)) :
    tagOfR (faceRec s)=[true] ∧ suffixOfR (faceRec s)=t ∧ RepresentsFace (itemOfR (faceRec s)) fc := by
  unfold BinaryTarget.parseFace at h
  obtain ⟨⟨a,s1⟩,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨b,s2⟩,hb,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨c,s3⟩,hc,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨ar,s4⟩,hd,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.some.injEq,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  obtain ⟨ta,va,ra⟩ := gamma_ok s a s1 ha
  have e1 : gRest (fc1 s)=s1 := ra
  obtain ⟨tb,vb,rb⟩ := gamma_ok s1 b s2 hb
  have e2 : gRest (fc2 s)=s2 := by simp only [fc2,e1]; exact rb
  obtain ⟨tc,vc,rc⟩ := gamma_ok s2 c s3 hc
  have e3 : gRest (fc3 s)=s3 := by simp only [fc3,e2]; exact rc
  obtain ⟨q,hq,eq⟩ := rat_lift s3 ar s4 hd
  have eq4 : fcq s=pairWords [true] (pairWords (encode q.negative q.numerator (denominatorField q)) s4) := by
    simp only [fcq,e3]; exact arithmeticRecordWord_success s3 q s4 hq
  have t2 : gTag (fc2 s)=[true] := by simp only [fc2,e1]; exact tb
  have t3 : gTag (fc3 s)=[true] := by simp only [fc3,e2]; exact tc
  have w2 : value (gVal (fc2 s))=b := by simp only [fc2,e1]; exact vb
  have w3 : value (gVal (fc3 s))=c := by simp only [fc3,e2]; exact vc
  subst eq
  refine ⟨?_,?_,?_⟩
  · simp [tagOfR,faceRec,pairWith,faceTag,combine_spec,eq4,tagOf,t2,t3,fc1,ta]
  · simp [suffixOfR,faceRec,pairWith,faceSuffix,eq4,suffixOf]
  · simp only [itemOfR,faceRec,pairWith,firstWord_pair,secondWord_pair,faceItem]
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · simpa [fc1,BinaryTarget.FaceCode.label] using va
    · simpa [BinaryTarget.FaceCode.label] using w2
    · simpa [BinaryTarget.FaceCode.label] using w3
    · simp only [recArea_record,eq4,scalarOf,firstWord_pair,secondWord_pair]
      exact scalar_represents q

theorem faceRec_fail (s : Complexity.Word) (h : BinaryTarget.parseFace s=none) :
    (tagOfR (faceRec s)).headD false=false := by
  simp only [tagOfR,faceRec,pairWith,firstWord_pair,faceTag,combine_spec,List.headD_cons]
  cases ha : BinaryTarget.parseNat s with
  | none => simp [fc1,gamma_fail s ha]
  | some pa =>
    rcases pa with ⟨a,s1⟩
    obtain ⟨ta,_,ra⟩ := gamma_ok s a s1 ha
    have e1 : gRest (fc1 s)=s1 := ra
    cases hb : BinaryTarget.parseNat s1 with
    | none => simp [fc2,e1,gamma_fail s1 hb]
    | some pb =>
      rcases pb with ⟨b,s2⟩
      obtain ⟨tb,_,rb⟩ := gamma_ok s1 b s2 hb
      have e2 : gRest (fc2 s)=s2 := by simp only [fc2,e1]; exact rb
      cases hc : BinaryTarget.parseNat s2 with
      | none => simp [fc3,e2,gamma_fail s2 hc]
      | some pc =>
        rcases pc with ⟨c,s3⟩
        obtain ⟨tc,_,rc⟩ := gamma_ok s2 c s3 hc
        have e3 : gRest (fc3 s)=s3 := by simp only [fc3,e2]; exact rc
        cases hq : BinaryRational.parse s3 with
        | none =>
          have := arith_tag_false s3 hq
          simp only [fcq,e3,this,Bool.and_false]
        | some pq =>
          rcases pq with ⟨q,s4⟩
          have r4 := (BinaryRational.parse_some s3 q s4 hq).1
          simp [BinaryTarget.parseFace,ha,hb,hc,r4] at h

end ConvexUnfolding.SectionG.StreamRecords
