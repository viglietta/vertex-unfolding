module

public import ConvexUnfolding.Development.CandidateGeometry

/-!
# Polynomial coordinate bounds before the nonoverlap decision

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The existing shared-denominator attachment theorem is applied to the actual
computed candidate using its unconditional physical-metric invariant. All
executed prefixes are covered, including candidates rejected for overlap.
These are arithmetic-size bounds, not an assumed machine-runtime certificate.
-/

@[expose] public section

namespace ConvexUnfolding.TargetRuntime.CandidateBounds

open Lean.Grind Std TriangleSemantics RationalTreeDevelopment
  SpatialDevelopmentCertificate ConnectedDevelopment CanonicalTreeUnfolding
  DeterministicTreeChecker RationalArea EncodedAttachment RationalHeight
  RootEncoding SpatialInputBounds BoundedDevelopmentCertificate CandidateGeometry

/-- A bounded common-denominator encoding bounds the reduced rational
coordinates of its decoded triangle by the very same exponent. -/
theorem decoded_height (t : RationalTriangle) (E : Nat)
    (ht : t.Bounded (2^E)) : TriangleHeight E (decodeTriangle t) := by
  intro j
  rw [corner_decode]
  constructor
  · change Height E ((t.numerator j).1/t.denominator : Rat)
    rw [←Rat.mkRat_eq_div]
    exact mkRat_bound _ _ _ t.denominator_positive (ht.2 j).1 ht.1
  · change Height E ((t.numerator j).2/t.denominator : Rat)
    rw [←Rat.mkRat_eq_div]
    exact mkRat_bound _ _ _ t.denominator_positive (ht.2 j).2 ht.1

/-- Every candidate face admits the established shared-denominator bound.
Only the finite input checks are assumed; overlap is immaterial. -/
theorem candidate_coordinate_bound (input : Input) (B : Nat)
    (hv : InputValid input)
    (hs : ∀i, i<input.length → SpatialHeight B (face input i))
    (i : Nat) (hi : i<input.length) :
    ∃out : RationalTriangle, decodeTriangle out=candidate input i ∧
      out.Bounded (2^(AreaHeight.coordinateOnlyExponent input.length B)) := by
  exact connected_input_encoding input.length hv.1 (24*B+16)
    (face input) (area input) (candidate input)
    (fun j hj => AreaHeight.spatial_height_enlarge (hs j hj))
    (fun j hj => AreaHeight.area_height (hs j hj) (hv.2.1 j hj).2)
    (fun j hj => (hv.2.1 j hj).2) (candidate_develops input hv)
    (tree_connected input hv _ (candidate_tree input hv)) (candidate_root input) i hi

/-- The actual reduced numerator and denominator of each computed planar
coordinate satisfy the bound, not just an alternative representation. -/
theorem candidate_height (input : Input) (B : Nat) (hv : InputValid input)
    (hs : ∀i, i<input.length → SpatialHeight B (face input i))
    (i : Nat) (hi : i<input.length) :
    TriangleHeight (AreaHeight.coordinateOnlyExponent input.length B) (candidate input i) := by
  obtain ⟨out,he,hb⟩ := candidate_coordinate_bound input B hv hs i hi
  rw [←he]
  exact decoded_height out _ hb

/-- Literal intermediate state of the existing deterministic constructor. -/
def candidatePrefix (input : Input) (n : Nat) : Nat → Triangle Rat :=
  canonicalPrefix (spatialRoot (face input 0) (area input 0))
    (parent input) (left input) (right input)
    (fun i => spatialData (face input i) (area input i)) n

/-- Each stored prefix value is either its already completed candidate face
or the exact root default. This includes every out-of-range lookup. -/
theorem prefix_value (input : Input) (n : Nat) (hn : n<input.length) (i : Nat) :
    ∃j, j<input.length ∧ j≤n ∧ candidatePrefix input n i=candidate input j := by
  by_cases hi : i≤n
  · refine ⟨i,by omega,hi,?_⟩
    exact (prefix_stable _ _ _ _ _ n (input.length-1) i hi (by omega)).symm
  · refine ⟨0,by omega,by omega,?_⟩
    rw [candidate_root]
    exact prefix_unprocessed _ _ _ _ _ n i (by omega)

/-- All rational values held at every executed constructor prefix have a
polynomial height bound, regardless of the eventual overlap decision. -/
theorem prefix_height (input : Input) (B : Nat) (hv : InputValid input)
    (hs : ∀i, i<input.length → SpatialHeight B (face input i))
    (n : Nat) (hn : n<input.length) (i : Nat) :
    TriangleHeight (AreaHeight.coordinateOnlyExponent input.length B)
      (candidatePrefix input n i) := by
  obtain ⟨j,hj,_,he⟩ := prefix_value input n hn i
  rw [he]
  exact candidate_height input B hv hs j hj

/-- The exact six rational values in any prefix admit an executable common
encoding with a linear-in-height bit budget. -/
theorem prefix_encoding_bits (input : Input) (B : Nat) (hv : InputValid input)
    (hs : ∀i, i<input.length → SpatialHeight B (face input i))
    (n : Nat) (hn : n<input.length) (i : Nat) :
    decodeTriangle (encodeTriangle (candidatePrefix input n i))=candidatePrefix input n i ∧
    triangleMagnitudeBits (encodeTriangle (candidatePrefix input n i)) ≤
      7*(6*AreaHeight.coordinateOnlyExponent input.length B+1) := by
  exact ⟨decode_encodeTriangle _,triangleMagnitudeBits_bound
    (encodeTriangle_bounded _ _ (prefix_height input B hv hs n hn i))⟩

/-- The exponent is explicitly polynomial in the number of faces and the
input-coordinate exponent. This loose product bound avoids natural subtraction. -/
theorem coordinate_exponent_polynomial (F B : Nat) :
    AreaHeight.coordinateOnlyExponent F B ≤ 15000*(F+1)*(B+1) := by
  unfold AreaHeight.coordinateOnlyExponent certificateExponent
  have hF : F-1≤F := by omega
  have hm := Nat.mul_le_mul_left (37*(24*B+16)+27) hF
  have hb : 6*(98*(24*B+16)+70)≤15000*(B+1) := by omega
  have hc : 37*(24*B+16)+27≤15000*(B+1) := by omega
  calc
    _ ≤ 15000*(B+1)+15000*(B+1)*F :=
      Nat.add_le_add hb (Nat.le_trans hm (Nat.mul_le_mul_right F hc))
    _ = 15000*(F+1)*(B+1) := by grind

/-- A uniform simple polynomial bounds every prefix coordinate's reduced
numerator and denominator, on accepting and rejecting valid inputs alike. -/
theorem prefix_height_polynomial (input : Input) (B : Nat) (hv : InputValid input)
    (hs : ∀i, i<input.length → SpatialHeight B (face input i))
    (n : Nat) (hn : n<input.length) (i : Nat) :
    TriangleHeight (15000*(input.length+1)*(B+1)) (candidatePrefix input n i) := by
  intro j
  have h := prefix_height input B hv hs n hn i j
  exact ⟨height_mono h.1 (coordinate_exponent_polynomial _ _),
    height_mono h.2 (coordinate_exponent_polynomial _ _)⟩

end ConvexUnfolding.TargetRuntime.CandidateBounds
