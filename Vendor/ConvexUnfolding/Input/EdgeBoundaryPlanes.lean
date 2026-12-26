module

public import ConvexUnfolding.Input.HullFacetUniqueness

/-!
# Constructing both boundary planes of every accepted geometric edge

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
-/

@[expose] public section
namespace ConvexUnfolding.EdgeBoundaryPlanes

open Lean.Grind Std RationalArea SupportingFaces FiniteHullGenerators
  RationalTriangleTransfer BinaryTarget ExtremeHull HullVertices HullDimension
  TriangleEdges FinitePlanePerturb ExposedSegments ExposedEdgeSoundness ExposedEdgeCompleteness
  HullEdgeIncidence MeshHullGeometry HullDimensionConverse EdgeNormalCone HullFacetUniqueness
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- The affine score relative to a fixed anchor. -/
def row (n a p : Point3 K) : K := dot n (fieldSub p a)

theorem row_self (n a : Point3 K) : row n a a=0 := by
  unfold row dot fieldSub
  grind

theorem row_add_scale (n m a p : Point3 K) (t : K) :
    row (fieldAdd n (fieldScale t m)) a p=row n a p+t*row m a p := by
  unfold row
  rw [dot_fieldAdd,dot_fieldScale]

theorem independent_normal_perturb_nonzero (n m : Point3 K)
    (hc : fieldCross n m≠fieldZero) (t : K) : fieldAdd n (fieldScale t m)≠fieldZero := by
  intro hz
  have hx := congrArg Point3.x hz
  have hy := congrArg Point3.y hz
  have hz' := congrArg Point3.z hz
  apply hc
  apply point_ext <;> unfold fieldAdd fieldScale fieldZero fieldCross at * <;> grind

/-- Explicit finite arithmetic data constructed in `edge_boundary_pair`.
This is output of the proof, not a condition supplied by the target input. -/
structure BoundaryPair (vs : List Q3) (a b : Point3 K) where
  n : Point3 K
  m : Point3 K
  τp : K
  τm : K
  qp : Q3
  qm : Q3
  cross_ne : fieldCross n m≠fieldZero
  on_b : row n a b=0
  tangent_b : row m a b=0
  strict : ∀q, q∈vs → liftQ q≠a → liftQ q≠b → row n a (liftQ q)<0
  τp_pos : 0<τp
  τm_pos : 0<τm
  plus_support : ∀q, q∈vs → row n a (liftQ q)+τp*row m a (liftQ q)≤0
  minus_support : ∀q, q∈vs → row n a (liftQ q)-τm*row m a (liftQ q)≤0
  qp_mem : qp∈vs
  qp_slope : 0<row m a (liftQ qp)
  qp_contact : row n a (liftQ qp)+τp*row m a (liftQ qp)=0
  qm_mem : qm∈vs
  qm_slope : row m a (liftQ qm)<0
  qm_contact : row n a (liftQ qm)-τm*row m a (liftQ qm)=0

/-- Construct both first-contact supporting planes from the actual accepted
finite body and an independent exposed edge. The tangent is explicitly tilted
so that some original vertices have each strict slope sign. -/
theorem edge_boundary_pair (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) (a b : Point3 K)
    (hedge : ExposedSegment (VertexSet vs) a b) : Nonempty (BoundaryPair vs a b) := by
  classical
  obtain ⟨hab,n,d,hn,hs,he⟩ := hedge
  have ha := (he a).mpr (inSegment_left a b)
  have hb := (he b).mpr (inSegment_right a b)
  have hnb : row n a b=0 := by unfold row; rw [dot_fieldSub,ha.2,hb.2]; grind
  have hs0 (q : Q3) (hq : q∈vs) : row n a (liftQ q)≤0 := by
    have hh := hs _ (vertexSet_of_mem vs q hq)
    unfold row
    rw [dot_fieldSub,ha.2]
    grind
  have hstrict (q : Q3) (hq : q∈vs) (hqa : liftQ q≠a) (hqb : liftQ q≠b) :
      row n a (liftQ q)<0 := by
    have hh := hs0 q hq
    have hnz : row n a (liftQ q)≠0 := by
      intro hz
      have hp : Exposed (VertexSet vs) n d (liftQ q) := by
        refine ⟨Hull.point (vertexSet_of_mem vs q hq),?_⟩
        unfold row at hz
        rw [dot_fieldSub,ha.2] at hz
        grind
      have hseg := (he _).mp hp
      have hv := hullFacets_listed_extreme (K:=K) vs fs hscan q hq
      rcases extreme_in_segment_endpoints (Body vs) a b (liftQ q) ha.1 hb.1 hv hseg with h | h
      · exact hqa h
      · exact hqb h
    grind
  have hfull := hullFacets_fullDimensional (K:=K) vs fs hscan
  obtain ⟨c,hc,hcn⟩ := fullDimensional_not_in_plane _ hfull n a hn
  obtain ⟨qc,hqc,hqcEq⟩ := (vertexSet_iff vs c).mp hc
  have hcn' : row n a c≠0 := hcn
  have hsc : row n a c<0 := by
    have hh : row n a c≤0 := by rw [hqcEq]; exact hs0 qc hqc
    grind
  have hnc : ¬Collinear a b c := by
    intro hh
    have hconst := collinear_functional a b c n hab hh (by
      unfold row at hnb
      rw [dot_fieldSub] at hnb
      grind)
    apply hcn
    rw [dot_fieldSub,hconst]
    grind
  let m0 := fieldCross (fieldSub b a) (fieldSub c a)
  have hm0 : m0≠fieldZero := fun h => hnc ((collinear_iff_fieldCross_zero a b c).mpr h)
  have hm0c : row m0 a c=0 := cross_dot_right _ _
  obtain ⟨x,hx,hxn⟩ := fullDimensional_not_in_plane _ hfull m0 a hm0
  obtain ⟨qx,hqx,hqxEq⟩ := (vertexSet_iff vs x).mp hx
  obtain ⟨m0,hm0,hm0b,hm0c,hm0x⟩ : ∃m0 : Point3 K, m0≠fieldZero ∧
      row m0 a b=0 ∧ row m0 a c=0 ∧ row m0 a x<0 := by
    by_cases hneg : row m0 a x<0
    · exact ⟨m0,hm0,cross_dot_left _ _,hm0c,hneg⟩
    · refine ⟨fieldScale (-1) m0,?_,?_,?_,?_⟩
      · intro hz
        have hx := congrArg Point3.x hz
        have hy := congrArg Point3.y hz
        have hz' := congrArg Point3.z hz
        apply hm0
        apply point_ext <;> unfold fieldScale fieldZero at * <;> grind
      · unfold row
        rw [dot_fieldScale,cross_dot_left]
        grind
      · unfold row at *
        rw [dot_fieldScale,hm0c]
        grind
      · unfold row at *
        rw [dot_fieldScale]
        grind
  have hxa : x≠a := by intro h; rw [h,row_self] at hm0x; grind
  have hxb : x≠b := by intro h; rw [h,hm0b] at hm0x; grind
  have hsx : row n a x<0 := by
    rw [hqxEq]
    exact hstrict qx hqx (by simpa only [←hqxEq] using hxa) (by simpa only [←hqxEq] using hxb)
  let α := row n a x
  let β := row m0 a x
  let m := fieldAdd (fieldScale α m0) (fieldScale (-β/2) n)
  have hα : α<0 := hsx
  have hβ : β<0 := hm0x
  have hαn : α≠0 := by grind
  have hβn : β≠0 := by grind
  have hhalf : 0< -β/2 := TriangleSemantics.positive_division (by grind) (by grind)
  have hmrow (p : Point3 K) : row m a p=α*row m0 a p+(-β/2)*row n a p := by
    dsimp [m]
    unfold row
    rw [dot_fieldAdd,dot_fieldScale,dot_fieldScale]
  have hmb : row m a b=0 := by rw [hmrow,hm0b,hnb]; grind
  have hmc : row m a c<0 := by
    rw [hmrow,hm0c]
    have hprod := OrderedRing.mul_pos hhalf (show 0< -row n a c from by grind)
    grind
  have hmx : 0<row m a x := by
    rw [hmrow]
    have hprod := OrderedRing.mul_pos (show 0< -α from by grind) (show 0< -β from by grind)
    have hprod' : 0<α*β := by grind
    have hh := TriangleSemantics.positive_division hprod' (show 0<(2:K) from by grind)
    change 0<α*β+(-β/2)*α
    grind
  have hcross0 : fieldCross n m0≠fieldZero := by
    intro hz
    obtain ⟨t,ht⟩ := cross_zero_multiple n m0 hn hz
    have hec : 0=t*row n a c := by
      rw [ht] at hm0c
      unfold row at *
      rw [dot_fieldScale] at hm0c
      exact hm0c.symm
    have ht0 : t=0 := by
      rcases Field.of_mul_eq_zero hec.symm with h | h
      · exact h
      · exact False.elim (hcn' h)
    apply hm0
    rw [ht,ht0]
    apply point_ext <;> unfold fieldScale fieldZero <;> grind
  have hcross : fieldCross n m≠fieldZero := by
    have hid : fieldCross n m=fieldScale α (fieldCross n m0) := by
      apply point_ext <;> unfold fieldCross m fieldAdd fieldScale <;> grind
    intro hz
    rw [hid] at hz
    have hx := congrArg Point3.x hz
    have hy := congrArg Point3.y hz
    have hz' := congrArg Point3.z hz
    apply hcross0
    apply point_ext <;> unfold fieldScale fieldZero at * <;> grind
  have hz_tangent (q : Q3) (hq : q∈vs) (hz : row n a (liftQ q)=0) : row m a (liftQ q)=0 := by
    have hp : Exposed (VertexSet vs) n d (liftQ q) := by
      refine ⟨Hull.point (vertexSet_of_mem vs q hq),?_⟩
      unfold row at hz
      rw [dot_fieldSub,ha.2] at hz
      grind
    have hh := segment_functional a b (liftQ q) m ((he _).mp hp) (by
      unfold row at hmb
      rw [dot_fieldSub] at hmb
      grind)
    unfold row
    rw [dot_fieldSub,hh]
    grind
  obtain ⟨τp,hτp,hpbound,qp,hqp,hqpSlope,hqpContact⟩ := rotate_to_contact vs
    (fun q => row n a (liftQ q)) (fun q => row m a (liftQ q)) hs0
    (by
      intro q hq ht
      have hnz : row n a (liftQ q)≠0 := by
        intro hz
        have hh := hz_tangent q hq hz
        grind
      have hh := hs0 q hq
      grind)
    ⟨qx,hqx,by rw [←hqxEq]; exact hmx⟩
  obtain ⟨τm,hτm,hmbound,qm,hqm,hqmSlope,hqmContact⟩ := rotate_to_contact vs
    (fun q => row n a (liftQ q)) (fun q => -row m a (liftQ q)) hs0
    (by
      intro q hq ht
      have hnz : row n a (liftQ q)≠0 := by
        intro hz
        have hh := hz_tangent q hq hz
        grind
      have hh := hs0 q hq
      grind)
    ⟨qc,hqc,by rw [←hqcEq]; grind⟩
  exact ⟨⟨n,m,τp,τm,qp,qm,hcross,hnb,hmb,hstrict,hτp,hτm,hpbound,
    (by intro q hq; have hh := hmbound q hq; grind),hqp,hqpSlope,hqpContact,
    hqm,(by grind),(by grind)⟩⟩

end ConvexUnfolding.EdgeBoundaryPlanes
