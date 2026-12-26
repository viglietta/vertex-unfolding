module

public import ConvexUnfolding.Input.HullValidationConverse
public import ConvexUnfolding.Input.FacetOrder
public import ConvexUnfolding.Input.MeshValidationComplete

/-!
# Exact independent geometric semantics of parsed hull data

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0

The supplied facet list is required to be the sorted complete list of ordinary
triangular supporting faces. This geometric predicate contains neither an
enumeration result nor a validator result. The actual hull and mesh validators
are proved equivalent to these independent conditions.
-/

@[expose] public section
namespace ConvexUnfolding.GeometricDataValidity

open Lean.Grind Std RationalArea SupportingFaces FiniteHullGenerators
  RationalTriangleTransfer BinaryTarget ExtremeHull HullVertices HullDimension
  TriangleEdges ExposedSegments ExposedEdgeSoundness ExposedEdgeCompleteness
  HullEdgeIncidence HullDimensionConverse HullFacetUniqueness
  SimplicialFaces HullValidationConverse FacetOrder MeshValidationComplete
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- A sorted valid triple denotes exactly a noncollinear triangular supporting
face of the independent convex hull. No candidate or validator call occurs. -/
def GeometricFacet (vs : List Q3) (f : FacetLabel) : Prop :=
  (f.a<f.b ∧ f.b<f.c ∧ f.c<vs.length) ∧
  (¬Collinear (liftQ (K:=K) (pointAt vs f.a))
    (liftQ (pointAt vs f.b)) (liftQ (pointAt vs f.c))) ∧
  ∃n : Point3 K, ∃d : K, n≠fieldZero ∧
    (∀p, VertexSet vs p → dot n p≤d) ∧
    ∀p, Exposed (VertexSet vs) n d p ↔
      InTriangle (liftQ (pointAt vs f.a)) (liftQ (pointAt vs f.b)) (liftQ (pointAt vs f.c)) p

theorem geometricFacet_supporting (vs : List Q3) (f : FacetLabel)
    (h : GeometricFacet (K:=K) vs f) : f∈candidates vs.length ∧ supporting vs f=true := by
  obtain ⟨hbnd,hnc,n,d,hn,hs,hface⟩ := h
  refine ⟨(mem_candidates _ f).mpr hbnd,?_⟩
  have ha := ((hface _).mpr ((triangle_hull_iff_barycentric _ _ _ _).mp
    (Hull.point (Or.inl rfl)))).2
  have hb := ((hface _).mpr ((triangle_hull_iff_barycentric _ _ _ _).mp
    (Hull.point (Or.inr (Or.inl rfl))))).2
  have hc := ((hface _).mpr ((triangle_hull_iff_barycentric _ _ _ _).mp
    (Hull.point (Or.inr (Or.inr rfl))))).2
  exact supporting_of_field_plane vs f n d hn
    (fun q hq => hs _ (vertexSet_of_mem vs q hq)) ha hb hc
    (fun hcol => hnc ((collinear_lift (K:=K) _ _ _).mpr hcol))

theorem mem_iff_geometricFacet (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) (f : FacetLabel) :
    f∈fs ↔ GeometricFacet (K:=K) vs f := by
  constructor
  · intro hf
    have hmem := (hullFacets_membership vs fs hscan f).mp hf
    have hnc : ¬Collinear (liftQ (K:=K) (pointAt vs f.a))
        (liftQ (pointAt vs f.b)) (liftQ (pointAt vs f.c)) := by
      intro hh
      exact hullFacets_noncollinear vs fs hscan f hf ((collinear_lift (K:=K) _ _ _).mp hh)
    obtain ⟨n,d,hn,hs⟩ := returned_strict_support_nonzero (K:=K) vs fs hscan f hf
    refine ⟨(mem_candidates _ f).mp hmem.1,hnc,n,d,hn,?_,?_⟩
    · exact strictTriangleSupport_vertex_halfspace _ _ _ _ _ _ hs
    · exact exposed_iff_triangle _ _ _ _ _ _ hs
  · intro h
    exact (hullFacets_membership vs fs hscan f).mpr (geometricFacet_supporting vs f h)

/-- Equality with the actual canonical hull result is equivalent to independent
body validity, lexicographic facet order, and exact geometric facet membership. -/
theorem hullFacets_eq_iff (vs : List Q3) (fs : List FacetLabel) :
    hullFacets vs=some fs ↔
      SimplicialHull (K:=K) vs ∧ fs.Pairwise Lex ∧
      ∀f, f∈fs ↔ GeometricFacet (K:=K) vs f := by
  constructor
  · intro hscan
    have hvalid := simplicialHull_of_hullFacets (K:=K) vs fs hscan
    have hc := hullFacets_of_simplicialHull vs hvalid
    have heq : fs=(candidates vs.length).filter (supporting vs) := Option.some.inj (hscan.symm.trans hc)
    refine ⟨hvalid,?_,mem_iff_geometricFacet vs fs hscan⟩
    rw [heq]
    exact filtered_candidates_pairwise vs.length (supporting vs)
  · rintro ⟨hvalid,horder,hmem⟩
    have hc := hullFacets_of_simplicialHull vs hvalid
    have horder' := filtered_candidates_pairwise vs.length (supporting vs)
    have heq : fs=(candidates vs.length).filter (supporting vs) :=
      lex_list_eq_of_mem_iff fs _ horder horder' (fun f =>
        (hmem f).trans (mem_iff_geometricFacet vs _ hc f).symm)
    rw [heq]
    exact hc

/-- Independent geometric validity of parsed data: the genuine extreme vertex
list, complete sorted triangular supporting faces, and positive exact spatial
area annotations. The literal parser handles binary syntax separately. -/
def GeometricData (d : Data) : Prop :=
  SimplicialHull (K:=K) (points d) ∧
    (faceLabels d).Pairwise Lex ∧
    (∀f, f∈faceLabels d ↔ GeometricFacet (K:=K) (points d) f) ∧
    InputAreas d

/-- Complete soundness and completeness of the actual mesh constructor against
the independent geometric data predicate. Edge incidence is constructed by
the literal implementation and derived from these hypotheses. -/
theorem meshFromData_nonempty_iff_geometry (d : Data) :
    (∃m, meshFromData d=some m) ↔ GeometricData (K:=K) d := by
  rw [meshFromData_nonempty_iff,hullFacets_eq_iff (K:=K)]
  unfold GeometricData
  constructor
  · rintro ⟨⟨hvalid,horder,hfacets⟩,harea⟩
    exact ⟨hvalid,horder,hfacets,harea⟩
  · rintro ⟨hvalid,horder,hfacets,harea⟩
    exact ⟨⟨hvalid,horder,hfacets⟩,harea⟩

/-- The literal binary parser followed by mesh construction accepts exactly
syntactically parsed data satisfying the independent geometric predicate. -/
theorem parseMesh_nonempty_iff_geometry (bits : Word) :
    (∃m, parseMesh bits=some m) ↔
      ∃d, parse bits=some d ∧ GeometricData (K:=K) d := by
  constructor
  · rintro ⟨m,hm⟩
    unfold parseMesh at hm
    obtain ⟨d,hd,hm⟩ := Option.bind_eq_some_iff.mp hm
    exact ⟨d,hd,(meshFromData_nonempty_iff_geometry d).mp ⟨m,hm⟩⟩
  · rintro ⟨d,hd,hgeom⟩
    obtain ⟨m,hm⟩ := (meshFromData_nonempty_iff_geometry d).mpr hgeom
    exact ⟨m,by simp [parseMesh,hd,hm]⟩

end ConvexUnfolding.GeometricDataValidity
