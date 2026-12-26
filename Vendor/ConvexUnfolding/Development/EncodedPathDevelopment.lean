module

public import ConvexUnfolding.Development.EncodedAttachment
public import ConvexUnfolding.Development.FiniteReachability

/-!
# Bounded integer encodings extracted from actual hinge paths

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Every step is an actual geometric hinge. Its two possible rational coefficients
come from the spatial face metric and area; rigidity selects the existing
placement. Corner relabelling restores the original face order without growth.
-/

@[expose] public section

namespace ConvexUnfolding.EncodedPathDevelopment

open Lean.Grind Std TriangleSemantics PlaneRigidity AffineNormalization
  RationalTriangleTransfer RationalTreeDevelopment RationalDevelopmentCertificate
  SpatialDevelopmentCertificate ConnectedDevelopment FiniteReachability
  RationalArea EncodedAttachment

attribute [local instance] Semiring.natCast Ring.intCast

/-- The two possible encoded coefficient pairs are computed from the spatial face. -/
def faceCoefficients (s : SpatialTriangle) (delta : Rat) (negative : Bool) : Coefficients :=
  let d := spatialData s delta
  coefficientsOfRats (d.p/d.s) ((if negative then -delta else delta)/d.s)

/-- A bound on the six possible coefficient pairs for the three cyclic incoming
edges and the two hinge sides. This predicate involves only spatial input data. -/
def FaceCoefficientBound (H : Nat) (s : SpatialTriangle) (delta : Rat) : Prop :=
  ∀negative : Bool, (faceCoefficients s delta negative).Bounded H ∧
    (faceCoefficients (rotateSpatial s) delta negative).Bounded H ∧
    (faceCoefficients (rotateSpatial (rotateSpatial s)) delta negative).Bounded H

/-- Exact rational values of the computed signed face coefficients. -/
theorem faceCoefficients_values (s : SpatialTriangle) (delta : Rat) (negative : Bool) :
    coefficientParallel (faceCoefficients s delta negative)=(spatialData s delta).p/(spatialData s delta).s ∧
    coefficientPerpendicular (faceCoefficients s delta negative)=
      (if negative then -delta else delta)/(spatialData s delta).s :=
  coefficientsOfRats_values _ _

/-- The semantic attachment is the specified triangle when the two endpoints
and the actual hinge vector agree. -/
theorem semanticAttach_eq (c : Coefficients) (parent q : Triangle Rat) (i j : Fin 3)
    (ha : corner parent i=q.a) (hb : corner parent j=q.b)
    (hv : sub q.c q.a=hinge (sub q.b q.a) (coefficientParallel c) (coefficientPerpendicular c)) :
    semanticAttach c parent i j=q := by
  unfold semanticAttach
  rw [ha,hb]
  dsimp only
  rw [←hv]
  have he : add q.a (sub q.c q.a)=q.c := by
    apply Prod.ext <;> unfold add sub <;> grind
  rw [he]

/-- Actual face rigidity selects one of the two input-defined rational
attachments, so the encoded child has both the exact position and the size bound. -/
theorem encoded_first_two {H M : Nat} (t : RationalTriangle) (q : Triangle Rat)
    (s : SpatialTriangle) (delta : Rat) (i j : Fin 3)
    (ha : corner (decodeTriangle t) i=q.a) (hb : corner (decodeTriangle t) j=q.b)
    (harea : AreaCertificate s delta) (hmetric : Develops q s)
    (ht : t.Bounded M) (hcoeff : ∀neg, (faceCoefficients s delta neg).Bounded H) :
    ∃out : RationalTriangle, decodeTriangle out=q ∧ out.Bounded (5*H*M) := by
  have hvalid := spatialData_valid s delta harea
  obtain ⟨hs,hp,hv⟩ := develops_realizes q s delta hmetric
  simp only [embed_self] at hs hp hv
  have hbase : sq (sub q.b q.a)≠0 := by rw [hs]; exact hvalid.1
  have hdelta : delta*delta=sq (sub q.b q.a)*(spatialData s delta).t-
      (spatialData s delta).p*(spatialData s delta).p := by
    rw [hs]
    exact hvalid.2
  have hh := hinge_two_choices (sub q.b q.a) (sub q.c q.a)
    (spatialData s delta).p (spatialData s delta).t delta hbase hp hv hdelta
  rw [hs] at hh
  rcases hh with hpos | hneg
  · have he := faceCoefficients_values s delta false
    refine ⟨attach (faceCoefficients s delta false) t i j,?_,attach_bounded (hcoeff false) ht i j⟩
    rw [decode_attach]
    apply semanticAttach_eq _ _ _ _ _ ha hb
    rw [he.1,he.2]
    exact hpos
  · have he := faceCoefficients_values s delta true
    refine ⟨attach (faceCoefficients s delta true) t i j,?_,attach_bounded (hcoeff true) ht i j⟩
    rw [decode_attach]
    apply semanticAttach_eq _ _ _ _ _ ha hb
    rw [he.1,he.2]
    exact hneg

/-- Restore the original order after the cyclic order `(b,c,a)`. -/
def undoRotate (i : Fin 3) : Fin 3 := if i.val=0 then 2 else if i.val=1 then 0 else 1

/-- Restore the original order after the cyclic order `(c,a,b)`. -/
def undoRotateTwice (i : Fin 3) : Fin 3 := if i.val=0 then 1 else if i.val=1 then 2 else 0

theorem restore_rotate (q : Triangle Rat) : reorderSemantic (rotate q) undoRotate=q := rfl

theorem restore_rotate_twice (q : Triangle Rat) :
    reorderSemantic (rotate (rotate q)) undoRotateTwice=q := rfl

/-- The second/third incoming corners require one cyclic relabelling. -/
theorem encoded_bc {H M : Nat} (t : RationalTriangle) (q : Triangle Rat)
    (s : SpatialTriangle) (delta : Rat) (i j : Fin 3)
    (hb : corner (decodeTriangle t) i=q.b) (hc : corner (decodeTriangle t) j=q.c)
    (harea : AreaCertificate s delta) (hmetric : Develops q s)
    (ht : t.Bounded M) (hcoeff : FaceCoefficientBound H s delta) :
    ∃out : RationalTriangle, decodeTriangle out=q ∧ out.Bounded (5*H*M) := by
  obtain ⟨out,hout,hbound⟩ := encoded_first_two t (rotate q) (rotateSpatial s) delta i j hb hc
    (rotate_area s delta harea) (rotate_develops q s hmetric) ht (fun n => (hcoeff n).2.1)
  refine ⟨reorderEncoded out undoRotate,?_,reorderEncoded_bounded hbound undoRotate⟩
  rw [decode_reorder,hout,restore_rotate]

/-- The third/first incoming corners require two cyclic relabellings. -/
theorem encoded_ca {H M : Nat} (t : RationalTriangle) (q : Triangle Rat)
    (s : SpatialTriangle) (delta : Rat) (i j : Fin 3)
    (hc : corner (decodeTriangle t) i=q.c) (ha : corner (decodeTriangle t) j=q.a)
    (harea : AreaCertificate s delta) (hmetric : Develops q s)
    (ht : t.Bounded M) (hcoeff : FaceCoefficientBound H s delta) :
    ∃out : RationalTriangle, decodeTriangle out=q ∧ out.Bounded (5*H*M) := by
  obtain ⟨out,hout,hbound⟩ := encoded_first_two t (rotate (rotate q))
    (rotateSpatial (rotateSpatial s)) delta i j hc ha
    (rotate_area _ delta (rotate_area s delta harea))
    (rotate_develops _ _ (rotate_develops q s hmetric)) ht (fun n => (hcoeff n).2.2)
  refine ⟨reorderEncoded out undoRotateTwice,?_,reorderEncoded_bounded hbound undoRotateTwice⟩
  rw [decode_reorder,hout,restore_rotate_twice]

/-- Any two distinct stored child corners can be the actual incoming hinge.
The output always restores the original spatial face's labels. -/
theorem encoded_two_corners {H M : Nat} (t : RationalTriangle) (q : Triangle Rat)
    (s : SpatialTriangle) (delta : Rat) (i j a b : Fin 3) (hab : a≠b)
    (ha : corner (decodeTriangle t) i=corner q a)
    (hb : corner (decodeTriangle t) j=corner q b)
    (harea : AreaCertificate s delta) (hmetric : Develops q s)
    (ht : t.Bounded M) (hcoeff : FaceCoefficientBound H s delta) :
    ∃out : RationalTriangle, decodeTriangle out=q ∧ out.Bounded (5*H*M) := by
  rcases fin3_cases a with rfl | rfl | rfl <;>
    rcases fin3_cases b with rfl | rfl | rfl <;>
    simp only [corner] at ha hb <;>
    first
    | exact False.elim (hab rfl)
    | exact encoded_first_two t q s delta i j ha hb harea hmetric ht (fun n => (hcoeff n).1)
    | exact encoded_first_two t q s delta j i hb ha harea hmetric ht (fun n => (hcoeff n).1)
    | exact encoded_bc t q s delta i j ha hb harea hmetric ht hcoeff
    | exact encoded_bc t q s delta j i hb ha harea hmetric ht hcoeff
    | exact encoded_ca t q s delta i j ha hb harea hmetric ht hcoeff
    | exact encoded_ca t q s delta j i hb ha harea hmetric ht hcoeff

/-- Every actual hinge transports an integer encoding with the same `5H`
amplification bound, independently of how the two stored edges are ordered. -/
theorem encoded_hinge {H M : Nat} (F : Nat) (faces : Nat → SpatialTriangle)
    (q : Nat → Triangle Rat) (delta : Nat → Rat) (i j : Nat)
    (t : RationalTriangle) (hdecode : decodeTriangle t=q i)
    (hhinge : Hinged F faces q i j) (ht : t.Bounded M)
    (harea : AreaCertificate (faces j) (delta j)) (hm : Develops (q j) (faces j))
    (hc : FaceCoefficientBound H (faces j) (delta j)) :
    ∃out : RationalTriangle, decodeTriangle out=q j ∧ out.Bounded (5*H*M) := by
  obtain ⟨_,_,a,b,c,d,_,hcd,_,_,he1,he2⟩ := hhinge
  have ha : corner (decodeTriangle t) a=corner (q j) c := by rw [hdecode]; exact he1
  have hb : corner (decodeTriangle t) b=corner (q j) d := by rw [hdecode]; exact he2
  exact encoded_two_corners t (q j) (faces j) (delta j) a b c d hcd ha hb harea hm ht hc

/-- Along an actual finite hinge walk, the endpoint has an exact encoding with
magnitude bound `M*(5H)^length`. No attachment trace is assumed as a premise. -/
theorem encoded_walk {H M : Nat} (F : Nat) (faces : Nat → SpatialTriangle)
    (q : Nat → Triangle Rat) (delta : Nat → Rat) (a b : Nat) (path : List Nat)
    (hw : Walk (Hinged F faces q) a path b)
    (harea : ∀i, i<F → AreaCertificate (faces i) (delta i))
    (hm : ∀i, i<F → Develops (q i) (faces i))
    (hc : ∀i, i<F → FaceCoefficientBound H (faces i) (delta i))
    (t : RationalTriangle) (hdecode : decodeTriangle t=q a) (ht : t.Bounded M) :
    ∃out : RationalTriangle, decodeTriangle out=q b ∧
      out.Bounded (M*(5*H)^path.length) := by
  induction hw generalizing M t with
  | nil a => exact ⟨t,hdecode,by simpa using ht⟩
  | @cons a b c path hedge htail ih =>
      have hb : b<F := hedge.2.1
      obtain ⟨next,hn,hnb⟩ := encoded_hinge F faces q delta a b t hdecode hedge ht
        (harea b hb) (hm b hb) (hc b hb)
      obtain ⟨out,ho,hob⟩ := ih next hn hnb
      refine ⟨out,ho,?_⟩
      simpa [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hob

/-- Actual connectivity supplies a short enough path to encode every face.
The denominator and numerators have linear binary exponent in the face count. -/
theorem connected_face_encoding {H M B R : Nat} (F : Nat) (hF : 0<F)
    (faces : Nat → SpatialTriangle) (q : Nat → Triangle Rat) (delta : Nat → Rat)
    (harea : ∀i, i<F → AreaCertificate (faces i) (delta i))
    (hm : ∀i, i<F → Develops (q i) (faces i))
    (hc : ∀i, i<F → FaceCoefficientBound H (faces i) (delta i))
    (hconn : Connected F faces q) (root : RationalTriangle)
    (hroot : decodeTriangle root=q 0) (ht : root.Bounded M)
    (hH : H≤2^B) (hM : M≤2^R) (i : Nat) (hi : i<F) :
    ∃out : RationalTriangle, decodeTriangle out=q i ∧
      out.Bounded (2^(R+(B+3)*(F-1))) := by
  obtain ⟨path,hw,hshort⟩ := reach_short_walk (Hinged F faces q) F 0 i hF
    (fun _ _ he => he.2.1) (hconn i hi)
  obtain ⟨out,ho,hob⟩ := encoded_walk F faces q delta 0 i path hw harea hm hc root hroot ht
  refine ⟨out,ho,hob.mono ?_⟩
  have hlen : path.length≤F-1 := by omega
  have he : R+(B+3)*path.length≤R+(B+3)*(F-1) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left (B+3) hlen) R
  exact Nat.le_trans (height_bound_le_pow hH hM)
    (Nat.pow_le_pow_right (by decide) he)

end ConvexUnfolding.EncodedPathDevelopment
