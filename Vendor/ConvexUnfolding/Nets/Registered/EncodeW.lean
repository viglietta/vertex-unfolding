module

public import ConvexUnfolding.Nets.Registered.Gamma
public import ConvexUnfolding.Machines.SupportingPlaneProgram
public import ConvexUnfolding.Machines.RegisteredListFold

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The registered CUN-v1 encoder of a represented physical body

Module `ConvexUnfolding.Nets.Registered.EncodeW`.

The registered constructor will compute the physical body in the data
conventions: rationals in the internal format `encode s n d` (read with
`SupportingPlaneProgram.Represents`; not necessarily reduced), points as
`pairWords x (pairWords y z)`, faces as `pairWords a (pairWords b (pairWords c area))` with
binary labels, lists as `RegisteredListFold.encodeList`, and the body as
`pairWords vertices faces`. This module gives the registered program `encW` that turns
such a word into the CUN-v1 word `encodeData b.data`.

Proved (no hypotheses beyond the representation relation):
* `ratCode_signedValue`: on reduced fields, `Interface.ratCode` of `signedValue` is the field triple;
* `ratCodeW_spec : Represents x q → ratCodeW x = encodeRat (ratCode q)`, all-input `PolyTime`,
  `|ratCodeW x| ≤ 12|x|+13` for every `x`;
* `vertexW_spec`, `faceW_spec`, the list concatenation `catMapW` (a registered fold with linear
  growth) and the registered list counter `countW`;
* `encW_spec : RepresentsBody w b → encW w = encodeData b.data` and `encW_polyTime : PolyTime encW`.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open Complexity
open ConvexUnfolding.BinaryTarget
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.SignedRationalNormalization (encode signedValue)
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionF.SupportingPlaneProgram (Represents RepresentsPoint)

/-! ## Elementwise relations -/

/-- Elementwise relation between two lists. -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → ListRel R as bs → ListRel R (a::as) (b::bs)

theorem ListRel.length_eq {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : ListRel R as bs) : as.length=bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem ListRel.flatMap_eq {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (g : α → W) (k : β → W) (hgk : ∀a b, R a b → g a=k b) (h : ListRel R as bs) :
    as.flatMap g=bs.flatMap k := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp [hgk _ _ hab,ih]

/-! ## Rational codes -/

theorem mkRat_num_den (a b : Nat) (hb : 0<b) (hc : Nat.gcd a b=1) :
    (mkRat (Int.ofNat a) b).num=Int.ofNat a ∧ (mkRat (Int.ofNat a) b).den=b := by
  have hg : b.gcd (Int.ofNat a).natAbs=1 := by
    simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]
    rw [Nat.gcd_comm]; exact hc
  refine ⟨?_,?_⟩
  · rw [Rat.num_mkRat,ite_eq_right (by omega),hg]; simp
  · rw [Rat.den_mkRat,ite_eq_right (by omega),hg]; simp

/-- On reduced fields with no negative zero, `ratCode` of the signed value is the field triple. -/
theorem ratCode_signedValue (s : Bool) (n d : W) (hd : 0<value d)
    (hc : Nat.gcd (value n) (value d)=1) (hz : value n=0 → s=false) :
    ratCode (signedValue s n d)=⟨s,value n,value d-1⟩ := by
  obtain ⟨hnum,hden⟩ := mkRat_num_den (value n) (value d) hd hc
  cases s with
  | false =>
    unfold ratCode signedValue
    simp only [Bool.false_eq_true,ite_false]
    rw [hnum,hden]
    simp
  | true =>
    have hn : 0<value n := Nat.pos_of_ne_zero (fun h => by simpa using hz h)
    unfold ratCode signedValue
    simp only [ite_true]
    rw [Rat.neg_num,Rat.neg_den,hnum,hden,BinaryTarget.RationalCode.mk.injEq]
    refine ⟨?_,?_,rfl⟩
    · simp [hn]
    · simp

/-- Registered CUN code of a rational word: normalize, sign bit,
gamma of the numerator, gamma of the denominator minus one. -/
def ratCodeW (x : W) : W :=
  appendWord (pairWith (fun x => firstWord (SectionE.SignedRationalNormalization.normalizeWord x))
    (fun x => appendWord (pairWith
      (fun x => gammaW (firstWord (secondWord (SectionE.SignedRationalNormalization.normalizeWord x))))
      (fun x => gammaW (decW (secondWord (secondWord (SectionE.SignedRationalNormalization.normalizeWord x)))))
      x)) x)

theorem ratCodeW_polyTime : PolyTime ratCodeW := by
  have hN := SectionE.SignedRationalNormalization.normalizeWord_polyTime
  exact polyTime_comp (g:=appendWord) appendWord_polyTime
    (pairWith_polyTime _ _ (polyTime_comp (g:=firstWord) firstWord_polyTime hN)
      (polyTime_comp (g:=appendWord) appendWord_polyTime
        (pairWith_polyTime _ _
          (polyTime_comp (g:=gammaW) gammaW_polyTime
            (polyTime_comp (g:=firstWord) firstWord_polyTime
              (polyTime_comp (g:=secondWord) secondWord_polyTime hN)))
          (polyTime_comp (g:=gammaW) gammaW_polyTime
            (polyTime_comp (g:=decW) decW_polyTime
              (polyTime_comp (g:=secondWord) secondWord_polyTime
                (polyTime_comp (g:=secondWord) secondWord_polyTime hN)))))))

theorem ratCodeW_spec {x : W} {q : Rat} (h : Represents x q) : ratCodeW x=encodeRat (ratCode q) := by
  obtain ⟨s,n,d,rfl,hd,rfl⟩ := h
  obtain ⟨_,_,hdpos,hcop,hzero⟩ := SectionE.SignedRationalNormalization.normalized_fields s n d hd
  rw [← SectionE.SignedRationalNormalization.normalized_value s n d hd,
    ratCode_signedValue _ _ _ hdpos hcop hzero]
  simp only [ratCodeW,pairWith,appendWord_pair]
  rw [SectionE.SignedRationalNormalization.normalizeWord_encoded]
  simp only [encode,firstWord_pair,secondWord_pair,gammaW_spec,decW_value,encodeRat]
  rfl

theorem ratCodeW_length (x : W) : (ratCodeW x).length≤12*x.length+13 := by
  have hs : (firstWord (SectionE.SignedRationalNormalization.normalizeWord x)).length=1 := by
    have e : firstWord (SectionE.SignedRationalNormalization.normalizeWord x)=
        SectionE.SignedRationalNormalization.signWord x := by
      simp [SectionE.SignedRationalNormalization.normalizeWord,pairWith]
    rw [e,SectionE.SignedRationalNormalization.signWord_spec]; rfl
  have hm : (secondWord (SectionE.SignedRationalNormalization.normalizeWord x)).length≤6*x.length+1 := by
    simp only [SectionE.SignedRationalNormalization.normalizeWord,pairWith,secondWord_pair,
      SectionE.SignedRationalNormalization.magnitudeWord]
    have h1 := SectionE.RationalNormalization.normalizeWord_length (secondWord x)
    have h2 := projections_length x
    omega
  have hp := projections_length (secondWord (SectionE.SignedRationalNormalization.normalizeWord x))
  have g1 := gammaW_length (firstWord (secondWord (SectionE.SignedRationalNormalization.normalizeWord x)))
  have g2 := gammaW_length (decW (secondWord (secondWord (SectionE.SignedRationalNormalization.normalizeWord x))))
  have g3 := decW_length (secondWord (secondWord (SectionE.SignedRationalNormalization.normalizeWord x)))
  simp only [ratCodeW,pairWith,appendWord_pair,List.length_append]
  omega

/-! ## Vertices and faces -/

/-- Registered code of a point word `pairWords x (pairWords y z)`. -/
def vertexW (v : W) : W :=
  appendWord (pairWith (fun v => ratCodeW (firstWord v))
    (fun v => appendWord (pairWith (fun v => ratCodeW (firstWord (secondWord v)))
      (fun v => ratCodeW (secondWord (secondWord v))) v)) v)

theorem vertexW_polyTime : PolyTime vertexW :=
  polyTime_comp (g:=appendWord) appendWord_polyTime
    (pairWith_polyTime _ _ (polyTime_comp (g:=ratCodeW) ratCodeW_polyTime firstWord_polyTime)
      (polyTime_comp (g:=appendWord) appendWord_polyTime
        (pairWith_polyTime _ _
          (polyTime_comp (g:=ratCodeW) ratCodeW_polyTime
            (polyTime_comp (g:=firstWord) firstWord_polyTime secondWord_polyTime))
          (polyTime_comp (g:=ratCodeW) ratCodeW_polyTime
            (polyTime_comp (g:=secondWord) secondWord_polyTime secondWord_polyTime)))))

theorem vertexW_spec {v : W} {p : RationalArea.Q3} (h : RepresentsPoint v p) :
    vertexW v=encodeVertex (pointCode p) := by
  obtain ⟨hx,hy,hz⟩ := h
  simp only [vertexW,pairWith,appendWord_pair,ratCodeW_spec hx,ratCodeW_spec hy,ratCodeW_spec hz,
    encodeVertex,pointCode,List.append_assoc]

theorem vertexW_length (v : W) : (vertexW v).length≤36*v.length+39 := by
  have h1 := ratCodeW_length (firstWord v)
  have h2 := ratCodeW_length (firstWord (secondWord v))
  have h3 := ratCodeW_length (secondWord (secondWord v))
  have p1 := projections_length v
  have p2 := projections_length (secondWord v)
  simp only [vertexW,pairWith,appendWord_pair,List.length_append]
  have e1 : 12*(firstWord v).length≤12*v.length := Nat.mul_le_mul_left _ (by omega)
  have e2 : 12*(firstWord (secondWord v)).length≤12*v.length := Nat.mul_le_mul_left _ (by omega)
  have e3 : 12*(secondWord (secondWord v)).length≤12*v.length := Nat.mul_le_mul_left _ (by omega)
  omega

/-- A face word `pairWords a (pairWords b (pairWords c area))` represents a facet record. -/
def RepresentsFace (f : W) (r : FacetLabel × Rat) : Prop :=
  ∃a b c ar : W, f=pairWords a (pairWords b (pairWords c ar)) ∧ value a=r.1.a ∧ value b=r.1.b ∧
    value c=r.1.c ∧ Represents ar r.2

/-- Registered code of a face word. -/
def faceW (f : W) : W :=
  appendWord (pairWith (fun f => gammaW (firstWord f))
    (fun f => appendWord (pairWith (fun f => gammaW (firstWord (secondWord f)))
      (fun f => appendWord (pairWith (fun f => gammaW (firstWord (secondWord (secondWord f))))
        (fun f => ratCodeW (secondWord (secondWord (secondWord f)))) f)) f)) f)

theorem faceW_polyTime : PolyTime faceW := by
  have s1 := secondWord_polyTime
  have s2 : PolyTime (fun f => secondWord (secondWord f)) := polyTime_comp (g:=secondWord) s1 s1
  have s3 : PolyTime (fun f => secondWord (secondWord (secondWord f))) :=
    polyTime_comp (g:=secondWord) s1 s2
  exact polyTime_comp (g:=appendWord) appendWord_polyTime
    (pairWith_polyTime _ _ (polyTime_comp (g:=gammaW) gammaW_polyTime firstWord_polyTime)
      (polyTime_comp (g:=appendWord) appendWord_polyTime
        (pairWith_polyTime _ _
          (polyTime_comp (g:=gammaW) gammaW_polyTime (polyTime_comp (g:=firstWord) firstWord_polyTime s1))
          (polyTime_comp (g:=appendWord) appendWord_polyTime
            (pairWith_polyTime _ _
              (polyTime_comp (g:=gammaW) gammaW_polyTime
                (polyTime_comp (g:=firstWord) firstWord_polyTime s2))
              (polyTime_comp (g:=ratCodeW) ratCodeW_polyTime s3))))))

theorem faceW_spec {f : W} {r : FacetLabel × Rat} (h : RepresentsFace f r) :
    faceW f=encodeFace ⟨r.1.a,r.1.b,r.1.c,ratCode r.2⟩ := by
  obtain ⟨a,b,c,ar,rfl,ha,hb,hc,hr⟩ := h
  simp only [faceW,pairWith,appendWord_pair,firstWord_pair,secondWord_pair,gammaW_spec,
    ratCodeW_spec hr,ha,hb,hc,encodeFace,List.append_assoc]

theorem faceW_length (f : W) : (faceW f).length≤18*f.length+22 := by
  have p1 := projections_length f
  have p2 := projections_length (secondWord f)
  have p3 := projections_length (secondWord (secondWord f))
  have h1 := gammaW_length (firstWord f)
  have h2 := gammaW_length (firstWord (secondWord f))
  have h3 := gammaW_length (firstWord (secondWord (secondWord f)))
  have h4 := ratCodeW_length (secondWord (secondWord (secondWord f)))
  simp only [faceW,pairWith,appendWord_pair,List.length_append]
  omega

/-! ## Registered list concatenation and counting -/

/-- Fold step appending the image of the next element. -/
def catStep (g : W → W) : W → W := fun w => appendWord (pairWith firstWord (fun w => g (secondWord w)) w)

theorem catStep_pair (g : W → W) (acc x : W) : catStep g (pairWords acc x)=acc++g x := by
  simp [catStep,pairWith]

/-- `catMapW g (encodeList xs) = xs.flatMap g`. -/
def catMapW (g : W → W) (w : W) : W := foldWord (catStep g) (pairWith (constWord []) (fun w => w) w)

theorem foldl_cat (g : W → W) (xs : List W) (acc : W) :
    xs.foldl (fun a x => catStep g (pairWords a x)) acc=acc++xs.flatMap g := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons,catStep_pair,ih,List.flatMap_cons,List.append_assoc]

theorem catMapW_spec (g : W → W) (xs : List W) : catMapW g (encodeList xs)=xs.flatMap g := by
  simp [catMapW,pairWith,constWord,foldWord_spec,foldl_cat]

theorem catMapW_polyTime (g : W → W) (hg : PolyTime g) (c d : Nat)
    (hlen : ∀x, (g x).length≤c*x.length+d) : PolyTime (catMapW g) := by
  have hstep : PolyTime (catStep g) :=
    polyTime_comp (g:=appendWord) appendWord_polyTime
      (pairWith_polyTime _ _ firstWord_polyTime (polyTime_comp (g:=g) hg secondWord_polyTime))
  have hfold := foldWord_polyTime (catStep g) hstep c d (fun acc x => by
    rw [catStep_pair,List.length_append]; have := hlen x; omega)
  exact polyTime_comp (g:=foldWord (catStep g)) hfold
    (pairWith_polyTime _ _ (constWord_polyTime []) polyTime_id)

/-- Registered binary count of the elements of an encoded list. -/
def countW (w : W) : W := foldWord (fun a => succW (firstWord a)) (pairWith (constWord []) (fun w => w) w)

theorem foldl_count (xs : List W) (acc : W) :
    value (xs.foldl (fun a x => succW (firstWord (pairWords a x))) acc)=value acc+xs.length := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    simp only [firstWord_pair,succW_value,List.length_cons]
    omega

theorem countW_value (xs : List W) : value (countW (encodeList xs))=xs.length := by
  simp only [countW,pairWith,constWord,foldWord_spec,foldl_count]
  simp [value]

theorem countW_polyTime : PolyTime countW := by
  have hfold := foldWord_polyTime (fun a => succW (firstWord a))
    (polyTime_comp (g:=succW) succW_polyTime firstWord_polyTime) 0 2 (fun acc x => by
      rw [firstWord_pair]; have := succW_length acc; omega)
  exact polyTime_comp (g:=foldWord _) hfold (pairWith_polyTime _ _ (constWord_polyTime []) polyTime_id)

/-! ## The body encoder -/

/-- A body word `pairWords (encodeList vs) (encodeList fs)` represents a physical body. -/
def RepresentsBody (w : W) (b : PhysicalBody) : Prop :=
  ∃vs fs : List W, w=pairWords (encodeList vs) (encodeList fs) ∧
    ListRel RepresentsPoint vs b.vertices ∧ ListRel RepresentsFace fs b.faces

/-- Registered CUN-v1 encoder of a body word. -/
def encW (w : W) : W :=
  appendWord (pairWith (constWord BinaryTarget.magic)
    (fun w => appendWord (pairWith (fun w => gammaW (countW (firstWord w)))
      (fun w => appendWord (pairWith (fun w => catMapW vertexW (firstWord w))
        (fun w => appendWord (pairWith (fun w => gammaW (countW (secondWord w)))
          (fun w => catMapW faceW (secondWord w)) w)) w)) w)) w)

theorem encW_polyTime : PolyTime encW := by
  have hv := catMapW_polyTime vertexW vertexW_polyTime 36 39 vertexW_length
  have hf := catMapW_polyTime faceW faceW_polyTime 18 22 faceW_length
  have hc := countW_polyTime
  have cat : ∀ f g : W → W, PolyTime f → PolyTime g → PolyTime (fun w => appendWord (pairWith f g w)) :=
    fun f g hf hg => polyTime_comp (g:=appendWord) appendWord_polyTime (pairWith_polyTime f g hf hg)
  exact cat _ _ (constWord_polyTime _)
    (cat _ _ (polyTime_comp (g:=gammaW) gammaW_polyTime (polyTime_comp (g:=countW) hc firstWord_polyTime))
      (cat _ _ (polyTime_comp (g:=catMapW vertexW) hv firstWord_polyTime)
        (cat _ _ (polyTime_comp (g:=gammaW) gammaW_polyTime (polyTime_comp (g:=countW) hc secondWord_polyTime))
          (polyTime_comp (g:=catMapW faceW) hf secondWord_polyTime))))

/-- **Meaning of the registered encoder**: on a word representing a physical body it outputs
exactly the CUN-v1 word `encodeData b.data` (which `BinaryTarget.parse` reads back,
`parse_physicalBody`). -/
theorem encW_spec {w : W} {b : PhysicalBody} (h : RepresentsBody w b) : encW w=encodeData b.data := by
  obtain ⟨vs,fs,rfl,hv,hf⟩ := h
  have ev : vs.flatMap vertexW=b.vertices.flatMap (fun p => encodeVertex (pointCode p)) :=
    ListRel.flatMap_eq _ _ (fun _ _ h => vertexW_spec h) hv
  have ef : fs.flatMap faceW=b.faces.flatMap (fun r => encodeFace ⟨r.1.a,r.1.b,r.1.c,ratCode r.2⟩) :=
    ListRel.flatMap_eq _ _ (fun _ _ h => faceW_spec h) hf
  simp only [encW,pairWith,appendWord_pair,constWord,firstWord_pair,secondWord_pair,gammaW_spec,
    countW_value,catMapW_spec,ev,ef,hv.length_eq,hf.length_eq,encodeData,PhysicalBody.data,
    List.length_map,List.flatMap_map,List.append_assoc]

end ConvexUnfolding.SectionI.Reg
