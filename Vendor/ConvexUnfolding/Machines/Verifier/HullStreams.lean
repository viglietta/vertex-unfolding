module

public import ConvexUnfolding.Machines.Verifier.StreamRecords

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Stream conversion: CUN bits to vertex and face lists (verifier stage 2)

`streamWord bits = pairWords tag (pairWords vertices faces)` is one registered
transducer on the original CUN input word (`streamWord_polyTime`, all inputs).
It follows the unchanged `BinaryTarget.parse` step by step: the 32-bit magic,
the Elias-gamma vertex count, the original count guard
`nv ≤ s1.length / 9` (as `nv * 9 ≤ s1.length`), the vertex records, the face
count and guard `nf ≤ s3.length / 6`, the face records and the empty tail.
Record loops run a unary counter `min (count, suffix length)`, so a huge
binary count on a short malformed input never causes a long loop.

Meaning (`streamWord_some`, `streamWord_none`, `streamTag_eq`):

* if `parse bits = some d` then the output is
  `pairWords [true] (pairWords (encodeList ws) (encodeList rs))` with
  `PointList ws (points d)` and `FaceList rs d.faces` (face records
  `pairWords a (pairWords b (pairWords c area))`, binary labels with
  `value a = f.a` etc., `Represents area f.area.value`);
* if `parse bits = none` then the tag is `[false]`;
* in all cases `firstWord (streamWord bits) = [(parse bits).isSome]`.

Coordinates and areas are the rational fields produced by the
inherited parser adapter (not gcd-reduced beyond what the canonical input
already guarantees). Labels are the canonical binary words produced by the
inherited gamma decoder.
-/

@[expose] public section
namespace ConvexUnfolding.SectionG.HullStreams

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
open ConvexUnfolding.SectionG.StreamTools
open ConvexUnfolding.SectionG.HullScan
open ConvexUnfolding.SectionG.StreamRecords

/-! ### Count guards -/

def nineW : Complexity.Word := [true,false,false,true]
def sixW : Complexity.Word := [false,true,true]

theorem nineW_value : value nineW=9 := rfl
theorem sixW_value : value sixW=6 := rfl

/-- The bit `[value (f w) * value k ≤ (g w).length]`. -/
def countOk (k : Complexity.Word) (f g : Complexity.Word → Complexity.Word) :
    Complexity.Word → Complexity.Word :=
  combine (fun a _ => !a) (lessOf (fun w => binOf (g w)) (productOf f (constWord k)))
    (lessOf (fun w => binOf (g w)) (productOf f (constWord k)))

theorem countOk_spec (k : Complexity.Word) (f g : Complexity.Word → Complexity.Word)
    (w : Complexity.Word) : countOk k f g w=[decide (value (f w)*value k≤(g w).length)] := by
  simp only [countOk,combine_spec,lessOf_spec,binOf_value,productOf_spec,product_value,constWord,
    List.headD_cons]
  by_cases h : (g w).length<value (f w)*value k
  · have h' : ¬value (f w)*value k≤(g w).length := by omega
    simp [h,h']
  · have h' : value (f w)*value k≤(g w).length := by omega
    simp [h,h']

theorem countOk_polyTime (k : Complexity.Word) (f g : Complexity.Word → Complexity.Word)
    (hf : PolyTime f) (hg : PolyTime g) : PolyTime (countOk k f g) := by
  have h := lessOf_polyTime _ _ (polyTime_comp (g:=binOf) binOf_polyTime hg)
    (productOf_polyTime _ _ hf (constWord_polyTime k))
  exact combine_polyTime _ _ _ h h

/-! ### The pipeline -/

def sN1 (bits : Complexity.Word) := BinaryGamma.wordFunction (dropBits 32 bits)
def sNv (bits : Complexity.Word) := gVal (sN1 bits)
def sS1 (bits : Complexity.Word) := gRest (sN1 bits)
def sC1 : Complexity.Word → Complexity.Word := countOk nineW sNv sS1
def sU1 (bits : Complexity.Word) := capWord (pairWith sNv sS1 bits)
def sL1 (bits : Complexity.Word) := recordLoop vertexRec (pairWith sS1 sU1 bits)
def sOk1 (bits : Complexity.Word) := firstWord (sL1 bits)
def sS2 (bits : Complexity.Word) := firstWord (secondWord (sL1 bits))
def sAccV (bits : Complexity.Word) := secondWord (secondWord (sL1 bits))
def sN2 (bits : Complexity.Word) := BinaryGamma.wordFunction (sS2 bits)
def sNf (bits : Complexity.Word) := gVal (sN2 bits)
def sS3 (bits : Complexity.Word) := gRest (sN2 bits)
def sC2 : Complexity.Word → Complexity.Word := countOk sixW sNf sS3
def sU2 (bits : Complexity.Word) := capWord (pairWith sNf sS3 bits)
def sL2 (bits : Complexity.Word) := recordLoop faceRec (pairWith sS3 sU2 bits)
def sOk2 (bits : Complexity.Word) := firstWord (sL2 bits)
def sS4 (bits : Complexity.Word) := firstWord (secondWord (sL2 bits))
def sAccF (bits : Complexity.Word) := secondWord (secondWord (sL2 bits))
def sEnd : Complexity.Word → Complexity.Word :=
  combine (fun a _ => !a) (fun b => nonemptyWord (sS4 b)) (fun b => nonemptyWord (sS4 b))

def streamTag : Complexity.Word → Complexity.Word :=
  combine (· && ·) (prefixW BinaryTarget.magic)
    (combine (· && ·) (fun b => gTag (sN1 b))
      (combine (· && ·) sC1
        (combine (· && ·) sOk1
          (combine (· && ·) (fun b => gTag (sN2 b))
            (combine (· && ·) sC2 (combine (· && ·) sOk2 sEnd))))))

/-- Stage 2 output: `pairWords tag (pairWords vertices faces)`. -/
def streamWord : Complexity.Word → Complexity.Word :=
  pairWith streamTag (pairWith (fun b => revWord (sAccV b)) (fun b => revWord (sAccF b)))

theorem streamWord_polyTime : PolyTime streamWord := by
  have hN1 : PolyTime sN1 := polyTime_comp (g:=BinaryGamma.wordFunction)
    BinaryGamma.wordFunction_polyTime (dropBits_polyTime 32)
  have hNv : PolyTime sNv := polyTime_comp (g:=gVal) gVal_polyTime hN1
  have hS1 : PolyTime sS1 := polyTime_comp (g:=gRest) gRest_polyTime hN1
  have hC1 : PolyTime sC1 := countOk_polyTime _ _ _ hNv hS1
  have hU1 : PolyTime sU1 := polyTime_comp (g:=capWord) capWord_polyTime (pairWith_polyTime _ _ hNv hS1)
  have hL1 : PolyTime sL1 := polyTime_comp (g:=recordLoop vertexRec)
    (recordLoop_polyTime vertexRec vertexRec_polyTime 100 300 vertexRec_length vertexRec_suffix)
    (pairWith_polyTime _ _ hS1 hU1)
  have hOk1 : PolyTime sOk1 := polyTime_comp (g:=firstWord) firstWord_polyTime hL1
  have hS2 : PolyTime sS2 := polyTime_comp (g:=fun v => firstWord (secondWord v))
    (firstWord_polyTime.comp secondWord_polyTime) hL1
  have hAV : PolyTime sAccV := polyTime_comp (g:=fun v => secondWord (secondWord v))
    (secondWord_polyTime.comp secondWord_polyTime) hL1
  have hN2 : PolyTime sN2 := polyTime_comp (g:=BinaryGamma.wordFunction)
    BinaryGamma.wordFunction_polyTime hS2
  have hNf : PolyTime sNf := polyTime_comp (g:=gVal) gVal_polyTime hN2
  have hS3 : PolyTime sS3 := polyTime_comp (g:=gRest) gRest_polyTime hN2
  have hC2 : PolyTime sC2 := countOk_polyTime _ _ _ hNf hS3
  have hU2 : PolyTime sU2 := polyTime_comp (g:=capWord) capWord_polyTime (pairWith_polyTime _ _ hNf hS3)
  have hL2 : PolyTime sL2 := polyTime_comp (g:=recordLoop faceRec)
    (recordLoop_polyTime faceRec faceRec_polyTime 100 300 faceRec_length faceRec_suffix)
    (pairWith_polyTime _ _ hS3 hU2)
  have hOk2 : PolyTime sOk2 := polyTime_comp (g:=firstWord) firstWord_polyTime hL2
  have hS4 : PolyTime sS4 := polyTime_comp (g:=fun v => firstWord (secondWord v))
    (firstWord_polyTime.comp secondWord_polyTime) hL2
  have hAF : PolyTime sAccF := polyTime_comp (g:=fun v => secondWord (secondWord v))
    (secondWord_polyTime.comp secondWord_polyTime) hL2
  have hE : PolyTime sEnd := combine_polyTime _ _ _
    (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime hS4)
    (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime hS4)
  have hT : PolyTime streamTag :=
    combine_polyTime _ _ _ (prefixW_polyTime _)
      (combine_polyTime _ _ _ (polyTime_comp (g:=gTag) gTag_polyTime hN1)
        (combine_polyTime _ _ _ hC1
          (combine_polyTime _ _ _ hOk1
            (combine_polyTime _ _ _ (polyTime_comp (g:=gTag) gTag_polyTime hN2)
              (combine_polyTime _ _ _ hC2 (combine_polyTime _ _ _ hOk2 hE))))))
  exact pairWith_polyTime _ _ hT
    (pairWith_polyTime _ _ (polyTime_comp (g:=revWord) revWord_polyTime hAV)
      (polyTime_comp (g:=revWord) revWord_polyTime hAF))

/-! ### Stage equations -/

theorem magic_bit (bits : Complexity.Word) :
    prefixW BinaryTarget.magic bits=[decide (bits.take 32=BinaryTarget.magic)] := by
  rw [prefixW_spec,BinaryTarget.magic_length]

theorem sN1_eq (bits : Complexity.Word) : sN1 bits=BinaryGamma.wordFunction (bits.drop 32) := by
  rw [sN1,dropBits_spec]

theorem sL1_eq (bits : Complexity.Word) :
    sL1 bits=iter (loopStep vertexRec) (min (value (sNv bits)) (sS1 bits).length)
      (pairWords [true] (pairWords (sS1 bits) [])) := by
  rw [sL1,pairWith,sU1,pairWith,capWord_spec,recordLoop_eq,unary_length]

theorem sL2_eq (bits : Complexity.Word) :
    sL2 bits=iter (loopStep faceRec) (min (value (sNf bits)) (sS3 bits).length)
      (pairWords [true] (pairWords (sS3 bits) [])) := by
  rw [sL2,pairWith,sU2,pairWith,capWord_spec,recordLoop_eq,unary_length]

theorem sEnd_eq (bits : Complexity.Word) : sEnd bits=[decide (sS4 bits=[])] := by
  rw [sEnd,combine_spec,nonemptyWord_spec]
  by_cases h : sS4 bits=[] <;> simp [h]

theorem pointList_of_repList {ws : List Complexity.Word} {vs : List BinaryTarget.VertexCode}
    (h : RepList (fun w v => RepresentsPoint w (BinaryTarget.VertexCode.point v)) ws vs) :
    PointList ws (vs.map BinaryTarget.VertexCode.point) := by
  induction h with
  | nil => exact PointList.nil
  | cons hp _ ih => exact PointList.cons hp ih

theorem count_le {n m k : Nat} (hk : 0<k) (h : n≤m/k) : n*k≤m := (Nat.le_div_iff_mul_le hk).mp h
theorem count_le' {n m k : Nat} (hk : 0<k) (h : n*k≤m) : n≤m/k := (Nat.le_div_iff_mul_le hk).mpr h

theorem tag_eq (bits : Complexity.Word) :
    firstWord (streamWord bits)=streamTag bits := by
  simp [streamWord,pairWith]

/-! ### Meaning on successful parses -/

theorem streamWord_some (bits : Complexity.Word) (d : BinaryTarget.Data)
    (h : BinaryTarget.parse bits=some d) :
    ∃ws rs, streamWord bits=pairWords [true] (pairWords (encodeList ws) (encodeList rs)) ∧
      PointList ws (BinaryTarget.points d) ∧ FaceList rs d.faces := by
  unfold BinaryTarget.parse at h
  split at h
  next hm =>
    obtain ⟨⟨nv,s1⟩,hnv,h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    next hvb =>
      obtain ⟨⟨vs,s2⟩,hvs,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨nf,s3⟩,hnf,h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      next hfb =>
        obtain ⟨⟨fs,s4⟩,hfs,h⟩ := Option.bind_eq_some_iff.mp h
        dsimp only at h
        split at h
        next he =>
          cases Option.some.inj h
          -- header and vertex count
          obtain ⟨t1,v1,r1⟩ := gamma_ok (bits.drop 32) nv s1 hnv
          have eT1 : gTag (sN1 bits)=[true] := by rw [sN1_eq]; exact t1
          have eNv : value (sNv bits)=nv := by rw [sNv,sN1_eq]; exact v1
          have eS1 : sS1 bits=s1 := by rw [sS1,sN1_eq]; exact r1
          have hc1 := count_le (by decide) hvb
          have eC1 : sC1 bits=[true] := by
            rw [sC1,countOk_spec,eNv,eS1,nineW_value]; simp [hc1]
          -- vertex loop
          have hmin1 : min (value (sNv bits)) (sS1 bits).length=nv := by
            rw [eNv,eS1]; omega
          obtain ⟨wsV,hwsV,hiterV⟩ := recordLoop_some vertexRec BinaryTarget.parseVertex
            (fun w v => RepresentsPoint w v.point) vertexRec_ok nv s1 vs s2 [] hvs
          have eL1 : sL1 bits=pairWords [true] (pairWords s2 (encodeList (wsV.reverse++[]))) := by
            rw [sL1_eq,hmin1,eS1]; exact hiterV
          have eOk1 : sOk1 bits=[true] := by simp [sOk1,eL1]
          have eS2 : sS2 bits=s2 := by simp [sS2,eL1]
          have eAV : sAccV bits=encodeList wsV.reverse := by simp [sAccV,eL1]
          -- face count
          obtain ⟨t2,v2,r2⟩ := gamma_ok s2 nf s3 hnf
          have eT2 : gTag (sN2 bits)=[true] := by rw [sN2,eS2]; exact t2
          have eNf : value (sNf bits)=nf := by rw [sNf,sN2,eS2]; exact v2
          have eS3 : sS3 bits=s3 := by rw [sS3,sN2,eS2]; exact r2
          have hc2 := count_le (by decide) hfb
          have eC2 : sC2 bits=[true] := by
            rw [sC2,countOk_spec,eNf,eS3,sixW_value]; simp [hc2]
          -- face loop
          have hmin2 : min (value (sNf bits)) (sS3 bits).length=nf := by
            rw [eNf,eS3]; omega
          obtain ⟨wsF,hwsF,hiterF⟩ := recordLoop_some faceRec BinaryTarget.parseFace
            RepresentsFace faceRec_ok nf s3 fs s4 [] hfs
          have eL2 : sL2 bits=pairWords [true] (pairWords s4 (encodeList (wsF.reverse++[]))) := by
            rw [sL2_eq,hmin2,eS3]; exact hiterF
          have eOk2 : sOk2 bits=[true] := by simp [sOk2,eL2]
          have eS4 : sS4 bits=s4 := by simp [sS4,eL2]
          have eAF : sAccF bits=encodeList wsF.reverse := by simp [sAccF,eL2]
          have eE : sEnd bits=[true] := by rw [sEnd_eq,eS4]; simp [he]
          have eM : prefixW BinaryTarget.magic bits=[true] := by rw [magic_bit]; simp [hm]
          refine ⟨wsV,wsF,?_,pointList_of_repList hwsV,hwsF⟩
          have eTag : streamTag bits=[true] := by
            simp only [streamTag,combine_spec,eM,eT1,eC1,eOk1,eT2,eC2,eOk2,eE,List.headD_cons,
              Bool.and_self]
          simp only [streamWord,pairWith,eTag,eAV,eAF,revWord_spec,List.reverse_reverse]
        next => simp at h
      next => simp at h
    next => simp at h
  next => simp at h

/-! ### Meaning on failed parses -/

theorem streamWord_none (bits : Complexity.Word) (h : BinaryTarget.parse bits=none) :
    firstWord (streamWord bits)=[false] := by
  rw [tag_eq]
  by_cases hm : bits.take 32=BinaryTarget.magic
  case neg =>
    have eM : prefixW BinaryTarget.magic bits=[false] := by rw [magic_bit]; simp [hm]
    simp [streamTag,combine_spec,eM]
  cases hnv : BinaryTarget.parseNat (bits.drop 32) with
  | none =>
    have eT1 : gTag (sN1 bits)=[false] := by rw [sN1_eq]; exact gamma_fail _ hnv
    simp [streamTag,combine_spec,eT1]
  | some p1 =>
  rcases p1 with ⟨nv,s1⟩
  obtain ⟨t1,v1,r1⟩ := gamma_ok (bits.drop 32) nv s1 hnv
  have eNv : value (sNv bits)=nv := by rw [sNv,sN1_eq]; exact v1
  have eS1 : sS1 bits=s1 := by rw [sS1,sN1_eq]; exact r1
  by_cases hvb : nv≤s1.length/9
  case neg =>
    have eC1 : sC1 bits=[false] := by
      rw [sC1,countOk_spec,eNv,eS1,nineW_value]
      have : ¬nv*9≤s1.length := fun hh => hvb (count_le' (by decide) hh)
      simp [this]
    simp [streamTag,combine_spec,eC1]
  have hmin1 : min (value (sNv bits)) (sS1 bits).length=nv := by
    have := count_le (by decide) hvb
    rw [eNv,eS1]; omega
  cases hvs : BinaryTarget.readMany BinaryTarget.parseVertex nv s1 with
  | none =>
    have eOk1 : (sOk1 bits).headD false=false := by
      rw [sOk1,sL1_eq,hmin1,eS1]
      exact recordLoop_none vertexRec BinaryTarget.parseVertex
        (fun s x t hp => ⟨(vertexRec_ok s x t hp).1,(vertexRec_ok s x t hp).2.1⟩)
        vertexRec_fail nv s1 [] hvs
    simp only [streamTag,combine_spec,eOk1,List.headD_cons,Bool.and_false,Bool.false_and]
  | some p2 =>
  rcases p2 with ⟨vs,s2⟩
  obtain ⟨wsV,_,hiterV⟩ := recordLoop_some vertexRec BinaryTarget.parseVertex
    (fun w v => RepresentsPoint w v.point) vertexRec_ok nv s1 vs s2 [] hvs
  have eL1 : sL1 bits=pairWords [true] (pairWords s2 (encodeList (wsV.reverse++[]))) := by
    rw [sL1_eq,hmin1,eS1]; exact hiterV
  have eS2 : sS2 bits=s2 := by simp [sS2,eL1]
  cases hnf : BinaryTarget.parseNat s2 with
  | none =>
    have eT2 : gTag (sN2 bits)=[false] := by rw [sN2,eS2]; exact gamma_fail _ hnf
    simp [streamTag,combine_spec,eT2]
  | some p3 =>
  rcases p3 with ⟨nf,s3⟩
  obtain ⟨t2,v2,r2⟩ := gamma_ok s2 nf s3 hnf
  have eNf : value (sNf bits)=nf := by rw [sNf,sN2,eS2]; exact v2
  have eS3 : sS3 bits=s3 := by rw [sS3,sN2,eS2]; exact r2
  by_cases hfb : nf≤s3.length/6
  case neg =>
    have eC2 : sC2 bits=[false] := by
      rw [sC2,countOk_spec,eNf,eS3,sixW_value]
      have : ¬nf*6≤s3.length := fun hh => hfb (count_le' (by decide) hh)
      simp [this]
    simp [streamTag,combine_spec,eC2]
  have hmin2 : min (value (sNf bits)) (sS3 bits).length=nf := by
    have := count_le (by decide) hfb
    rw [eNf,eS3]; omega
  cases hfs : BinaryTarget.readMany BinaryTarget.parseFace nf s3 with
  | none =>
    have eOk2 : (sOk2 bits).headD false=false := by
      rw [sOk2,sL2_eq,hmin2,eS3]
      exact recordLoop_none faceRec BinaryTarget.parseFace
        (fun s x t hp => ⟨(faceRec_ok s x t hp).1,(faceRec_ok s x t hp).2.1⟩)
        faceRec_fail nf s3 [] hfs
    simp only [streamTag,combine_spec,eOk2,List.headD_cons,Bool.and_false,Bool.false_and]
  | some p4 =>
  rcases p4 with ⟨fs,s4⟩
  obtain ⟨wsF,_,hiterF⟩ := recordLoop_some faceRec BinaryTarget.parseFace
    RepresentsFace faceRec_ok nf s3 fs s4 [] hfs
  have eL2 : sL2 bits=pairWords [true] (pairWords s4 (encodeList (wsF.reverse++[]))) := by
    rw [sL2_eq,hmin2,eS3]; exact hiterF
  have eS4 : sS4 bits=s4 := by simp [sS4,eL2]
  by_cases he : s4=[]
  · exfalso
    have : BinaryTarget.parse bits=some ⟨vs,fs⟩ := by
      simp [BinaryTarget.parse,hm,hnv,hvb,hvs,hnf,hfb,hfs,he]
    rw [h] at this
    simp at this
  · have eE : sEnd bits=[false] := by rw [sEnd_eq,eS4]; simp [he]
    simp [streamTag,combine_spec,eE]

/-- On every input word the tag is exactly the success of the original parser. -/
theorem streamTag_eq (bits : Complexity.Word) :
    firstWord (streamWord bits)=[(BinaryTarget.parse bits).isSome] := by
  cases h : BinaryTarget.parse bits with
  | none => simpa using streamWord_none bits h
  | some d =>
    obtain ⟨ws,rs,he,_,_⟩ := streamWord_some bits d h
    simp [he]

end ConvexUnfolding.SectionG.HullStreams
