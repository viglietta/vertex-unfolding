module

public import ConvexUnfolding.Input.EdgeBoundaryPlanes

/-!
# Every accepted exposed edge belongs to exactly two returned facets

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
-/

@[expose] public section
namespace ConvexUnfolding.TwoIncidentFacets

open Lean.Grind Std RationalArea SupportingFaces FiniteHullGenerators
  RationalTriangleTransfer BinaryTarget ExtremeHull HullVertices HullDimension
  TriangleEdges ExposedSegments ExposedEdgeSoundness ExposedEdgeCompleteness
  HullEdgeIncidence MeshHullGeometry HullDimensionConverse EdgeNormalCone HullFacetUniqueness
  EdgeBoundaryPlanes
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

abbrev facetSet (vs : List Q3) (f : FacetLabel) : Point3 K → Prop :=
  InTriangle (liftQ (pointAt vs f.a)) (liftQ (pointAt vs f.b)) (liftQ (pointAt vs f.c))

/-- A noncollinear triple contains a corner outside any given two-point set. -/
theorem noncollinear_corner_outside_pair (x y z a b : Point3 K)
    (hnc : ¬Collinear x y z) :
    (x≠a ∧ x≠b) ∨ (y≠a ∧ y≠b) ∨ (z≠a ∧ z≠b) := by
  classical
  by_cases hx : x=a ∨ x=b
  · by_cases hy : y=a ∨ y=b
    · by_cases hz : z=a ∨ z=b
      · have hc : Collinear x y z := by
          rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;>
            rw [hx,hy,hz] <;> unfold Collinear <;> grind
        exact False.elim (hnc hc)
      · exact Or.inr (Or.inr ⟨fun h => hz (Or.inl h),fun h => hz (Or.inr h)⟩)
    · exact Or.inr (Or.inl ⟨fun h => hy (Or.inl h),fun h => hy (Or.inr h)⟩)
  · exact Or.inl ⟨fun h => hx (Or.inl h),fun h => hx (Or.inr h)⟩

/-- There are exactly two distinct actual facet labels containing an arbitrary
independent exposed segment of an accepted hull. The proof derives both
facets and excludes every other supporting-plane direction algebraically. -/
theorem exposedSegment_two_facets (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) (a b : Point3 K)
    (hedge : ExposedSegment (VertexSet vs) a b) :
    ∃fp fm : FacetLabel, fp∈fs ∧ fm∈fs ∧ fp≠fm ∧
      ∀f, f∈fs → (facetSet vs f a ∧ facetSet vs f b ↔ f=fp ∨ f=fm) := by
  classical
  obtain ⟨P⟩ := edge_boundary_pair vs fs hscan a b hedge
  have hab := hedge.1
  have hextreme := exposedSegment_endpoints_extreme _ a b hedge
  have ha : Body vs a := hextreme.1.1
  have hb : Body vs b := hextreme.2.1
  let NP := fieldAdd P.n (fieldScale P.τp P.m)
  let NM := fieldAdd P.n (fieldScale (-P.τm) P.m)
  have hNP : NP≠fieldZero := independent_normal_perturb_nonzero _ _ P.cross_ne _
  have hNM : NM≠fieldZero := independent_normal_perturb_nonzero _ _ P.cross_ne _
  have hNPb : row NP a b=0 := by
    rw [row_add_scale,P.on_b,P.tangent_b]
    grind
  have hNMb : row NM a b=0 := by
    rw [row_add_scale,P.on_b,P.tangent_b]
    grind
  have hNPq : row NP a (liftQ P.qp)=0 := by rw [row_add_scale]; exact P.qp_contact
  have hNMq : row NM a (liftQ P.qm)=0 := by
    rw [row_add_scale]
    have hh := P.qm_contact
    grind
  have hNPs (q : Q3) (hq : q∈vs) : dot NP (liftQ q)≤dot NP a := by
    have hh : row NP a (liftQ q)≤0 := by rw [row_add_scale]; exact P.plus_support q hq
    unfold row at hh
    rw [dot_fieldSub] at hh
    grind
  have hNMs (q : Q3) (hq : q∈vs) : dot NM (liftQ q)≤dot NM a := by
    have hh : row NM a (liftQ q)≤0 := by
      rw [row_add_scale]
      have hh := P.minus_support q hq
      grind
    unfold row at hh
    rw [dot_fieldSub] at hh
    grind
  have hmb : dot P.m b=dot P.m a := by
    have hh := P.tangent_b
    unfold row at hh
    rw [dot_fieldSub] at hh
    grind
  have hncPlus : ¬Collinear a b (liftQ P.qp) := by
    intro hcol
    have hh := collinear_functional a b (liftQ P.qp) P.m hab hcol hmb
    have hh' := P.qp_slope
    unfold row at hh'
    rw [dot_fieldSub,hh] at hh'
    grind
  have hncMinus : ¬Collinear a b (liftQ P.qm) := by
    intro hcol
    have hh := collinear_functional a b (liftQ P.qm) P.m hab hcol hmb
    have hh' := P.qm_slope
    unfold row at hh'
    rw [dot_fieldSub,hh] at hh'
    grind
  have hpb : dot NP b=dot NP a := by unfold row at hNPb; rw [dot_fieldSub] at hNPb; grind
  have hmb' : dot NM b=dot NM a := by unfold row at hNMb; rw [dot_fieldSub] at hNMb; grind
  have hpq : dot NP (liftQ P.qp)=dot NP a := by unfold row at hNPq; rw [dot_fieldSub] at hNPq; grind
  have hmq : dot NM (liftQ P.qm)=dot NM a := by unfold row at hNMq; rw [dot_fieldSub] at hNMq; grind
  obtain ⟨fp,hfp,hfpEq⟩ := hullFacets_complete_over_field vs fs hscan NP (dot NP a) hNP hNPs
    a b (liftQ P.qp) ⟨ha,rfl⟩ ⟨hb,hpb⟩
    ⟨Hull.point (vertexSet_of_mem vs P.qp P.qp_mem),hpq⟩ hncPlus
  obtain ⟨fm,hfm,hfmEq⟩ := hullFacets_complete_over_field vs fs hscan NM (dot NM a) hNM hNMs
    a b (liftQ P.qm) ⟨ha,rfl⟩ ⟨hb,hmb'⟩
    ⟨Hull.point (vertexSet_of_mem vs P.qm P.qm_mem),hmq⟩ hncMinus
  have hfpA : facetSet vs fp a := (hfpEq a).mp ⟨ha,rfl⟩
  have hfpB : facetSet vs fp b := (hfpEq b).mp ⟨hb,hpb⟩
  have hfmA : facetSet vs fm a := (hfmEq a).mp ⟨ha,rfl⟩
  have hfmB : facetSet vs fm b := (hfmEq b).mp ⟨hb,hmb'⟩
  have hneq : fp≠fm := by
    intro he
    have htri := (hfpEq (liftQ P.qp)).mp
      ⟨Hull.point (vertexSet_of_mem vs P.qp P.qp_mem),hpq⟩
    rw [he] at htri
    have hplane := ((hfmEq (liftQ P.qp)).mpr htri).2
    have hz : row NM a (liftQ P.qp)=0 := by unfold row; rw [dot_fieldSub,hplane]; grind
    rw [row_add_scale] at hz
    have hh := P.qp_contact
    have hprod := OrderedRing.mul_pos
      (show 0<P.τp+P.τm from by have h0:=P.τp_pos; have h1:=P.τm_pos; grind) P.qp_slope
    have hid : (P.τp+P.τm)*row P.m a (liftQ P.qp)=0 := by grind
    rw [hid] at hprod
    grind
  refine ⟨fp,fm,hfp,hfm,hneq,?_⟩
  intro f hf
  constructor
  · rintro ⟨hfA,hfB⟩
    obtain ⟨nf,df,hnf,hsf⟩ := returned_strict_support_nonzero (K:=K) vs fs hscan f hf
    have hnfa : dot nf a=df := ((exposed_iff_triangle _ _ _ _ _ _ hsf a).mpr hfA).2
    have hnfb : dot nf b=df := ((exposed_iff_triangle _ _ _ _ _ _ hsf b).mpr hfB).2
    have hrowb : row nf a b=0 := by unfold row; rw [dot_fieldSub,hnfa,hnfb]; grind
    have hu : fieldSub b a≠fieldZero := by
      intro hz
      have hx := congrArg Point3.x hz
      have hy := congrArg Point3.y hz
      have hz' := congrArg Point3.z hz
      apply hab
      apply point_ext <;> unfold fieldSub fieldZero at * <;> grind
    obtain ⟨A,B,hspan⟩ := edge_normal_span (fieldSub b a) P.n P.m nf hu P.cross_ne
      P.on_b P.tangent_b hrowb
    have hnonzero : A≠0 ∨ B≠0 := by
      by_cases hA : A=0
      · right
        intro hB
        apply hnf
        rw [hspan,hA,hB]
        apply point_ext <;> unfold fieldAdd fieldScale fieldZero <;> grind
      · exact Or.inl hA
    have hscore (p : Point3 K) : row nf a p=A*row P.n a p+B*row P.m a p := by
      unfold row
      rw [hspan,dot_fieldAdd,dot_fieldScale,dot_fieldScale]
    have hhalf (q : Q3) (hq : q∈vs) : row nf a (liftQ q)≤0 := by
      have hh := strictTriangleSupport_vertex_halfspace _ _ _ _ _ _ hsf _ (vertexSet_of_mem vs q hq)
      unfold row
      rw [dot_fieldSub,hnfa]
      grind
    have hnc : ¬Collinear (liftQ (K:=K) (pointAt vs f.a))
        (liftQ (pointAt vs f.b)) (liftQ (pointAt vs f.c)) :=
      fun h => hullFacets_noncollinear vs fs hscan f hf ((collinear_lift (K:=K) _ _ _).mp h)
    obtain ⟨q,hqCorner,hqa,hqb⟩ : ∃q : Q3,
        (q=pointAt vs f.a ∨ q=pointAt vs f.b ∨ q=pointAt vs f.c) ∧ liftQ q≠a ∧ liftQ q≠b := by
      rcases noncollinear_corner_outside_pair _ _ _ a b hnc with hh | hh | hh
      · exact ⟨pointAt vs f.a,Or.inl rfl,hh⟩
      · exact ⟨pointAt vs f.b,Or.inr (Or.inl rfl),hh⟩
      · exact ⟨pointAt vs f.c,Or.inr (Or.inr rfl),hh⟩
    have hfc := (mem_candidates _ f).mp ((hullFacets_membership vs fs hscan f).mp hf).1
    have hq : q∈vs := by
      rcases hqCorner with h | h | h <;> rw [h] <;> apply pointAt_mem <;> omega
    have hqPlane : dot nf (liftQ q)=df := by
      rcases hqCorner with h | h | h
      · rw [h]; exact hsf.plane_a
      · rw [h]; exact hsf.plane_b
      · rw [h]; exact hsf.plane_c
    have hqScore : A*row P.n a (liftQ q)+B*row P.m a (liftQ q)=0 := by
      rw [←hscore]
      unfold row
      rw [dot_fieldSub,hqPlane,hnfa]
      grind
    have hAp : A*row P.n a (liftQ P.qp)+B*row P.m a (liftQ P.qp)≤0 := by
      rw [←hscore]
      exact hhalf P.qp P.qp_mem
    have hAm : A*row P.n a (liftQ P.qm)+B*row P.m a (liftQ P.qm)≤0 := by
      rw [←hscore]
      exact hhalf P.qm P.qm_mem
    have hboundary := coefficients_on_boundary
      (row P.n a (liftQ P.qp)) (row P.m a (liftQ P.qp))
      (row P.n a (liftQ P.qm)) (row P.m a (liftQ P.qm))
      (row P.n a (liftQ q)) (row P.m a (liftQ q)) P.τp P.τm A B
      P.τp_pos P.τm_pos P.qp_slope P.qm_slope P.qp_contact P.qm_contact hAp hAm
      (P.strict q hq hqa hqb) (P.plus_support q hq) (P.minus_support q hq) hqScore hnonzero
    have hA : A≠0 := by have hh:=hboundary.1; grind
    have hfEq (p : Point3 K) : facetSet vs f p ↔ Exposed (VertexSet vs) nf (dot nf a) p := by
      rw [hnfa]
      exact (exposed_iff_triangle _ _ _ _ _ _ hsf p).symm
    rcases hboundary.2 with hp | hm
    · left
      have hscale : nf=fieldScale A NP := by
        rw [hspan,hp]
        apply point_ext <;> unfold NP fieldAdd fieldScale <;> grind
      apply returned_facet_extensional (K:=K) vs fs hscan f fp hf hfp
      intro p
      exact (hfEq p).trans ((exposed_normal_scale _ NP nf a A hA hscale p).trans (hfpEq p))
    · right
      have hscale : nf=fieldScale A NM := by
        rw [hspan,hm]
        apply point_ext <;> unfold NM fieldAdd fieldScale <;> grind
      apply returned_facet_extensional (K:=K) vs fs hscan f fm hf hfm
      intro p
      exact (hfEq p).trans ((exposed_normal_scale _ NM nf a A hA hscale p).trans (hfmEq p))
  · intro h
    rcases h with rfl | rfl
    · exact ⟨hfpA,hfpB⟩
    · exact ⟨hfmA,hfmB⟩

end ConvexUnfolding.TwoIncidentFacets
