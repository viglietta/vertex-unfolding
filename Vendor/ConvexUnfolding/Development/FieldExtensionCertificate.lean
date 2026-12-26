module

public import ConvexUnfolding.Development.ConnectedDevelopment

/-!
# Rational certificates and developments over arbitrary ordered fields

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The rational checker and actual hinge/metric semantics commute with the
canonical rational embedding. The resulting existential equivalence concerns
these independent geometric definitions; it asserts no complexity class.
-/

@[expose] public section

namespace ConvexUnfolding.FieldExtensionCertificate

open Lean.Grind Std TriangleSemantics RationalTriangleTransfer PlaneRigidity
  AffineNormalization RationalTreeDevelopment RationalDevelopmentCertificate
  SpatialDevelopmentCertificate ConnectedDevelopment

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Canonical rational interpretation preserves and reflects nonzero triangle area. -/
theorem nondegenerate_lift (q : Triangle Rat) :
    Nondegenerate (liftTriangle (K:=K) q) ↔ Nondegenerate q := by
  classical
  unfold Nondegenerate
  change orient (liftPoint q.a) (liftPoint q.b) (liftPoint q.c)≠0 ↔ orient q.a q.b q.c≠0
  rw [orient_lift]
  exact not_congr (embed_eq_zero (K:=K) (orient q.a q.b q.c))

variable [DecidableLT K] [DecidableEq K]

/-- The entire finite orientation-independent check has the identical Boolean
answer over Rat and over its interpretation in any ordered field. -/
theorem checkLayout_lift (F : Nat) (q : Nat → Triangle Rat) :
    checkLayout F (fun i => liftTriangle (K:=K) (q i))=checkLayout F q := by
  simp only [checkLayout, nondegenerate_lift, checkPair_lift]

omit [DecidableLT K] [DecidableEq K] in
/-- The rational finite check exactly expresses disjoint, nondegenerate faces
in any ordered field, including all field-valued interior-intersection points. -/
theorem rational_layout_certificate (F : Nat) (q : Nat → Triangle Rat) :
    checkLayout F q=true ↔
      (∀i, i<F → Nondegenerate (liftTriangle (K:=K) (q i))) ∧
      PairwiseDisjoint F (fun i => liftTriangle (K:=K) (q i)) := by
  classical
  rw [← checkLayout_lift (K:=K), checkLayout_correct]

omit [DecidableLT K] [DecidableEq K] in
/-- A literal rational hinge remains a hinge after interpreting its planar
coordinates in another ordered field. The spatial edge is unchanged. -/
theorem hinged_lift (F : Nat) (faces : Nat → SpatialTriangle)
    (q : Nat → Triangle Rat) (i j : Nat) (h : Hinged F faces q i j) :
    Hinged F faces (fun k => liftTriangle (K:=K) (q k)) i j := by
  obtain ⟨hi,hj,a,b,c,d,hab,hcd,hs1,hs2,he1,he2⟩ := h
  refine ⟨hi,hj,a,b,c,d,hab,hcd,hs1,hs2,?_,?_⟩
  · rw [corner_lift,corner_lift,he1]
  · rw [corner_lift,corner_lift,he2]

omit [DecidableLT K] [DecidableEq K] in
/-- The actual connected-hinge relation transfers from rational coordinates. -/
theorem connected_lift (F : Nat) (faces : Nat → SpatialTriangle)
    (q : Nat → Triangle Rat) (h : Connected F faces q) :
    Connected F faces (fun i => liftTriangle (K:=K) (q i)) := by
  intro i hi
  exact reach_map _ _ (hinged_lift F faces q) 0 i (h i hi)

omit [DecidableLT K] [DecidableEq K] in
/-- Canonical interpretation preserves and reflects all hinge-path connectivity. -/
theorem connected_lift_iff (F : Nat) (faces : Nat → SpatialTriangle)
    (q : Nat → Triangle Rat) :
    Connected F faces (fun i => liftTriangle (K:=K) (q i)) ↔ Connected F faces q := by
  constructor
  · intro h
    exact connected_reflect F faces (fun i => liftTriangle (K:=K) (q i)) q
      (fun _ _ => rfl) h
  · exact connected_lift F faces q

omit [DecidableLT K] [DecidableEq K] in
/-- An accepted rational certificate with the required metrics and connectivity
is a genuine nonoverlapping development over every ordered field. -/
theorem rational_certificate_sound (F : Nat) (faces : Nat → SpatialTriangle)
    (r : Nat → Triangle Rat) (hc : Connected F faces r)
    (hm : ∀i, i<F → Develops (r i) (faces i)) (hcheck : checkLayout F r=true) :
    Connected F faces (fun i => liftTriangle (K:=K) (r i)) ∧
      (∀i, i<F → Develops (liftTriangle (K:=K) (r i)) (faces i)) ∧
      PairwiseDisjoint F (fun i => liftTriangle (K:=K) (r i)) := by
  refine ⟨connected_lift F faces r hc,?_,
    ((rational_layout_certificate (K:=K) F r).mp hcheck).2⟩
  intro i hi
  exact (develops_lift (K:=K) (r i) (faces i)).mpr (hm i hi)

omit [DecidableLT K] [DecidableEq K] in
/-- Connected nonoverlap developments of valid rational-area spatial triangles
exist over an ordered field exactly when an accepted rational certificate exists.
The rational side fixes the root to the explicitly computed physical-scale root. -/
theorem exists_development_iff_rational_certificate (F : Nat) (hF : 0<F)
    (faces : Nat → SpatialTriangle) (delta : Nat → Rat)
    (harea : ∀i, i<F → AreaCertificate (faces i) (delta i)) :
    (∃q : Nat → Triangle K, Connected F faces q ∧
      (∀i, i<F → Develops (q i) (faces i)) ∧ PairwiseDisjoint F q) ↔
    (∃r : Nat → Triangle Rat, r 0=spatialRoot (faces 0) (delta 0) ∧
      Connected F faces r ∧ (∀i, i<F → Develops (r i) (faces i)) ∧
      checkLayout F r=true) := by
  constructor
  · intro ⟨q,hc,hm,hd⟩
    obtain ⟨r,hr,hcr,hmr,hcheck,_⟩ := connected_development_certificate
      F hF faces delta q harea hm hc hd
    exact ⟨r,hr,hcr,hmr,hcheck⟩
  · intro ⟨r,_,hc,hm,hcheck⟩
    exact ⟨fun i => liftTriangle (r i), rational_certificate_sound F faces r hc hm hcheck⟩

end ConvexUnfolding.FieldExtensionCertificate
