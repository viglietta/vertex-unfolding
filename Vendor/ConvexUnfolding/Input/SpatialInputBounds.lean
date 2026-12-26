module

public import ConvexUnfolding.Development.RootEncoding

/-!
# Explicit spatial input bounds for rational development encodings

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Every bound is derived from the actual reduced numerator and denominator of
the supplied rational coordinates and doubled areas. The constants are
conservative; the resulting binary exponent is linear in input height and
linear in the face-path length.
-/

@[expose] public section

namespace ConvexUnfolding.SpatialInputBounds

open Lean.Grind Std TriangleSemantics PlaneRigidity RationalTreeDevelopment
  SpatialDevelopmentCertificate ConnectedDevelopment RationalArea EncodedAttachment
  EncodedPathDevelopment RationalHeight RootEncoding

/-- Every coordinate of an actual rational spatial point has exponent bound B. -/
def Point3Height (B : Nat) (p : Q3) : Prop := Height B p.x ∧ Height B p.y ∧ Height B p.z

/-- All nine stored spatial coordinates of a face have the same exponent bound. -/
def SpatialHeight (B : Nat) (s : SpatialTriangle) : Prop :=
  Point3Height B s.a ∧ Point3Height B s.b ∧ Point3Height B s.c

/-- Increasing a spatial coordinate bound preserves it. -/
theorem point3_height_mono {A B : Nat} {p : Q3} (h : Point3Height A p) (hab : A≤B) :
    Point3Height B p := ⟨height_mono h.1 hab,height_mono h.2.1 hab,height_mono h.2.2 hab⟩

/-- Exact spatial subtraction has the scalar rational subtraction bound. -/
theorem sub3_height {A B : Nat} {u v : Q3} (hu : Point3Height A u) (hv : Point3Height B v) :
    Point3Height (A+B+1) (sub3 u v) :=
  ⟨height_sub hu.1 hv.1,height_sub hu.2.1 hv.2.1,height_sub hu.2.2 hv.2.2⟩

/-- Scalar multiplication adds the rational exponents coordinatewise. -/
theorem scale3_height {A B : Nat} {a : Rat} {u : Q3}
    (ha : Height A a) (hu : Point3Height B u) : Point3Height (A+B) (scale3 a u) :=
  ⟨height_mul ha hu.1,height_mul ha hu.2.1,height_mul ha hu.2.2⟩

/-- The actual three-term spatial dot product has an explicit reduced height bound. -/
theorem dot3_height {A B : Nat} {u v : Q3} (hu : Point3Height A u) (hv : Point3Height B v) :
    Height (3*(A+B)+2) (dot3 u v) := by
  have h := height_add (height_add (height_mul hu.1 hv.1) (height_mul hu.2.1 hv.2.1))
    (height_mul hu.2.2 hv.2.2)
  exact height_mono h (by omega)

/-- Squared spatial length uses the same scalar arithmetic bound. -/
theorem sq3_height {A : Nat} {u : Q3} (hu : Point3Height A u) :
    Height (6*A+2) (sq3 u) :=
  height_mono (dot3_height hu hu) (by omega)

/-- Every cross-product coordinate is a difference of two products. -/
theorem cross3_height {A B : Nat} {u v : Q3} (hu : Point3Height A u) (hv : Point3Height B v) :
    Point3Height (2*(A+B)+1) (cross3 u v) := by
  refine ⟨?_,?_,?_⟩
  · exact height_mono (height_sub (height_mul hu.2.1 hv.2.2) (height_mul hu.2.2 hv.2.1)) (by omega)
  · exact height_mono (height_sub (height_mul hu.2.2 hv.1) (height_mul hu.1 hv.2.2)) (by omega)
  · exact height_mono (height_sub (height_mul hu.1 hv.2.1) (height_mul hu.2.1 hv.1)) (by omega)

/-- The coordinate-axis normal has height exponent zero. -/
theorem axis3_height : Point3Height 0 axis3 := ⟨height_zero,height_zero,height_one⟩

/-- The exact rational Householder code has a fixed arithmetic expression size.
Its coordinate heights are bounded even when considered on arbitrary inputs. -/
theorem flatten3_height {N U : Nat} {n u : Q3} (hn : Point3Height N n) (hu : Point3Height U u) :
    Point3Height (10*N+4*U+16) (flatten3 n u) := by
  unfold flatten3
  split
  · exact point3_height_mono hu (by omega)
  · have hw := sub3_height hn axis3_height
    have hdot := dot3_height hw hu
    have hnum := height_mul height_two hdot
    have hden := sq3_height hw
    have hcoef := height_div hnum hden
    have hscaled := scale3_height hcoef hw
    have h := sub3_height hu hscaled
    exact point3_height_mono h (by omega)

/-- Cyclic face relabelling leaves the input-coordinate height condition unchanged. -/
theorem rotateSpatial_height {B : Nat} {s : SpatialTriangle} (h : SpatialHeight B s) :
    SpatialHeight B (rotateSpatial s) := ⟨h.2.1,h.2.2,h.1⟩

/-- Both actual spatial side vectors have exponent at most `2B+1`. -/
theorem spatial_sides_height {B : Nat} {s : SpatialTriangle} (h : SpatialHeight B s) :
    Point3Height (2*B+1) (sideU s) ∧ Point3Height (2*B+1) (sideV s) := by
  exact ⟨point3_height_mono (sub3_height h.2.1 h.1) (by omega),
    point3_height_mono (sub3_height h.2.2 h.1) (by omega)⟩

/-- Spatial Gram entries have explicit height bounds depending only on the input height. -/
theorem spatial_data_height {B : Nat} {s : SpatialTriangle} (h : SpatialHeight B s) (delta : Rat) :
    Height (12*B+8) (spatialData s delta).s ∧
    Height (12*B+8) (spatialData s delta).p ∧
    Height (12*B+8) (spatialData s delta).t := by
  obtain ⟨hu,hv⟩ := spatial_sides_height h
  exact ⟨height_mono (sq3_height hu) (by omega),
    height_mono (dot3_height hu hv) (by omega),height_mono (sq3_height hv) (by omega)⟩

/-- The computed rational area normal has reduced coordinate exponent at most `9B+5`. -/
theorem rationalNormal_height {B : Nat} {s : SpatialTriangle} {delta : Rat}
    (hs : SpatialHeight B s) (hd : Height B delta) :
    Point3Height (9*B+5) (rationalNormal (sideU s) (sideV s) delta) := by
  obtain ⟨hu,hv⟩ := spatial_sides_height hs
  have hc := cross3_height hu hv
  have hi := height_div height_one hd
  exact point3_height_mono (scale3_height hi hc) (by omega)

/-- The six physical-scale root coordinates have exponent at most `98B+70`. -/
theorem spatialRoot_height {B : Nat} {s : SpatialTriangle} {delta : Rat}
    (hs : SpatialHeight B s) (hd : Height B delta) :
    TriangleHeight (98*B+70) (spatialRoot s delta) := by
  have hn := rationalNormal_height hs hd
  obtain ⟨hu,hv⟩ := spatial_sides_height hs
  have hfu : Point3Height (98*B+70)
      (flatten3 (rationalNormal (sideU s) (sideV s) delta) (sideU s)) :=
    point3_height_mono (flatten3_height hn hu) (by omega)
  have hfv : Point3Height (98*B+70)
      (flatten3 (rationalNormal (sideU s) (sideV s) delta) (sideV s)) :=
    point3_height_mono (flatten3_height hn hv) (by omega)
  intro i
  rcases fin3_cases i with rfl | rfl | rfl
  · exact ⟨height_mono height_zero (by omega),height_mono height_zero (by omega)⟩
  · exact ⟨hfu.1,hfu.2.1⟩
  · exact ⟨hfv.1,hfv.2.1⟩

/-- An explicit common integer root encoding has exponent at most `6(98B+70)`. -/
theorem encoded_root_bound {B : Nat} {s : SpatialTriangle} {delta : Rat}
    (hs : SpatialHeight B s) (hd : Height B delta) :
    (encodeTriangle (spatialRoot s delta)).Bounded (2^(6*(98*B+70))) :=
  encodeTriangle_bounded _ _ (spatialRoot_height hs hd)

/-- One of the two actual encoded hinge coefficient pairs has exponent at most `37B+24`. -/
theorem face_coefficients_bound {B : Nat} {s : SpatialTriangle} {delta : Rat}
    (hs : SpatialHeight B s) (hd : Height B delta) (negative : Bool) :
    (faceCoefficients s delta negative).Bounded (2^(37*B+24)) := by
  obtain ⟨hss,hp,ht⟩ := spatial_data_height hs delta
  have halpha := height_div hp hss
  have hsign : Height B (if negative then -delta else delta) := by
    cases negative
    · exact hd
    · exact height_neg hd
  have hbeta := height_div hsign hss
  have h := coefficientsOfRats_height halpha hbeta
  have he : (12*B+8+(12*B+8))+(B+(12*B+8))=37*B+24 := by omega
  simpa only [faceCoefficients,he] using h

/-- All six spatially determined incoming-edge/sign choices have the same
explicit coefficient bound; no layout-dependent coefficient oracle remains. -/
theorem face_coefficient_bound {B : Nat} {s : SpatialTriangle} {delta : Rat}
    (hs : SpatialHeight B s) (hd : Height B delta) :
    FaceCoefficientBound (2^(37*B+24)) s delta := by
  intro negative
  exact ⟨face_coefficients_bound hs hd negative,
    face_coefficients_bound (rotateSpatial_height hs) hd negative,
    face_coefficients_bound (rotateSpatial_height (rotateSpatial_height hs)) hd negative⟩

/-- The resulting uniform stored-coordinate exponent as a concrete expression
in the face count and the input numerator/denominator exponent. -/
def certificateExponent (F B : Nat) : Nat := 6*(98*B+70)+(37*B+27)*(F-1)

/-- Every face in an actual connected rational development with the prescribed
physical root has an exact common integer encoding bounded solely by input size. -/
theorem connected_input_encoding (F : Nat) (hF : 0<F) (B : Nat)
    (faces : Nat → SpatialTriangle) (delta : Nat → Rat) (q : Nat → Triangle Rat)
    (hs : ∀i, i<F → SpatialHeight B (faces i))
    (hd : ∀i, i<F → Height B (delta i))
    (harea : ∀i, i<F → AreaCertificate (faces i) (delta i))
    (hm : ∀i, i<F → Develops (q i) (faces i)) (hc : Connected F faces q)
    (hroot : q 0=spatialRoot (faces 0) (delta 0)) (i : Nat) (hi : i<F) :
    ∃out : RationalTriangle, decodeTriangle out=q i ∧ out.Bounded (2^(certificateExponent F B)) := by
  have hb := encoded_root_bound (hs 0 hF) (hd 0 hF)
  have hrd : decodeTriangle (encodeTriangle (spatialRoot (faces 0) (delta 0)))=q 0 :=
    (decode_encodeTriangle _).trans hroot.symm
  have hcoeff : ∀j, j<F → FaceCoefficientBound (2^(37*B+24)) (faces j) (delta j) :=
    fun j hj => face_coefficient_bound (hs j hj) (hd j hj)
  exact connected_face_encoding F hF faces q delta harea hm hcoeff hc
    (encodeTriangle (spatialRoot (faces 0) (delta 0))) hrd hb
    (Nat.le_refl _) (Nat.le_refl _) i hi

end ConvexUnfolding.SpatialInputBounds
