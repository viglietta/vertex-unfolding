module

public import ConvexUnfolding.Input.ExtremeHull

/-!
# Exact extreme vertices of the body accepted by the actual hull scan

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
-/

@[expose] public section
namespace ConvexUnfolding.HullVertices

open Lean.Grind Std RationalArea SupportingFaces FiniteHullGenerators
  RationalTriangleTransfer BinaryTarget ExtremeHull

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- The supplied rational generators canonically interpreted in the field. -/
abbrev VertexSet (vs : List Q3) : Point3 K → Prop := LiftedVertices (supportVertices vs)

/-- The independent convex-combination hull of those generators. -/
abbrev Body (vs : List Q3) : Point3 K → Prop := Hull (VertexSet vs)

/-- Literal input checks follow from a successful actual hull enumeration. -/
theorem hullFacets_input_checks (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) :
    (4≤vs.length ∧ vs.Nodup) ∧ fullDimension vs=true := by
  unfold hullFacets at hscan
  split at hscan
  next hc => simpa only [Bool.and_eq_true,decide_eq_true_eq] using hc
  next => simp at hscan

/-- The actual used-vertex scan covers every supplied index by a returned facet. -/
theorem hullFacets_vertex_index_covered (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) (i : Nat) (hi : i<vs.length) :
    ∃f, f∈fs ∧ (i=f.a ∨ i=f.b ∨ i=f.c) := by
  unfold hullFacets at hscan
  split at hscan
  next =>
    dsimp at hscan
    split at hscan
    next hc =>
      cases Option.some.inj hscan
      simp only [Bool.and_eq_true] at hc
      have h := (List.all_eq_true.mp hc.2) i (List.mem_range.mpr hi)
      obtain ⟨f,hf,hfi⟩ := List.any_eq_true.mp h
      exact ⟨f,hf,by simpa [containsVertex] using hfi⟩
    next => simp at hscan
  next => simp at hscan

/-- A returned facet's three actual rational points are noncollinear. -/
theorem hullFacets_noncollinear (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) (f : FacetLabel) (hf : f∈fs) :
    ¬Collinear (supportPoint (pointAt vs f.a))
      (supportPoint (pointAt vs f.b)) (supportPoint (pointAt vs f.c)) := by
  have hs := ((hullFacets_membership vs fs hscan f).mp hf).2
  simp only [supporting,Bool.and_eq_true,decide_eq_true_eq] at hs
  intro hc
  have hz : cross3 (sub3 (pointAt vs f.b) (pointAt vs f.a))
      (sub3 (pointAt vs f.c) (pointAt vs f.a))=⟨0,0,0⟩ := by
    apply supportPoint_injective
    apply point_ext
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2
  have hn := hs.1
  unfold normal at hn
  rw [hz] at hn
  exact hn (by unfold sq3 dot3; grind)

/-- The finite support test gives an actual strict supporting plane in every
ordered extension; no facet existence or completeness property is assumed. -/
theorem returned_strict_support (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) (f : FacetLabel) (hf : f∈fs) :
    ∃ n : Point3 K, ∃ d : K,
      StrictTriangleSupport (VertexSet vs)
        (liftQ (pointAt vs f.a)) (liftQ (pointAt vs f.b)) (liftQ (pointAt vs f.c)) n d := by
  have h := (List.all_eq_true.mp (hullFacets_all_supports vs fs hscan)) f hf
  unfold strictSupport at h
  rw [Bool.or_eq_true] at h
  rcases h with hp | hn
  · refine ⟨liftQ (normal vs f),embed (dot3 (normal vs f) (pointAt vs f.a)),?_⟩
    exact rational_support_over_field _ _ _ _ _ _ hp
  · refine ⟨liftQ (scale3 (-1) (normal vs f)),
      embed (dot3 (scale3 (-1) (normal vs f)) (pointAt vs f.a)),?_⟩
    exact rational_support_over_field _ _ _ _ _ _ hn

/-- Every corner of every returned triangle is an extreme point of the whole
independent convex hull, including decompositions with nonrational endpoints. -/
theorem returned_triangle_corners_extreme (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) (f : FacetLabel) (hf : f∈fs) :
    Extreme (Body (K:=K) vs) (liftQ (pointAt vs f.a)) ∧
    Extreme (Body (K:=K) vs) (liftQ (pointAt vs f.b)) ∧
    Extreme (Body (K:=K) vs) (liftQ (pointAt vs f.c)) := by
  obtain ⟨n,d,hs⟩ := returned_strict_support (K:=K) vs fs hscan f hf
  have hhalf := strictTriangleSupport_vertex_halfspace _ _ _ _ _ _ hs
  have hface := exposed_isFace _ n d hhalf
  have hnc := hullFacets_noncollinear vs fs hscan f hf
  have hnc' : ¬Collinear (liftQ (K:=K) (pointAt vs f.a))
      (liftQ (pointAt vs f.b)) (liftQ (pointAt vs f.c)) := by
    intro h
    exact hnc ((collinear_lift (K:=K) _ _ _).mp h)
  have ht := triangle_corners_extreme _ _ _ hnc'
  have he (p : Point3 K) :
      InTriangle (liftQ (pointAt vs f.a)) (liftQ (pointAt vs f.b)) (liftQ (pointAt vs f.c)) p ↔
      Exposed (VertexSet vs) n d p := (exposed_iff_triangle _ _ _ _ _ _ hs p).symm
  exact ⟨extreme_of_face _ _ hface _ ((extreme_congr _ _ he _).mp ht.1),
    extreme_of_face _ _ hface _ ((extreme_congr _ _ he _).mp ht.2.1),
    extreme_of_face _ _ hface _ ((extreme_congr _ _ he _).mp ht.2.2)⟩

/-- Every listed point of an accepted body is extreme; redundant input points
are excluded by the actual used-vertex and strict-triangle checks. -/
theorem hullFacets_listed_extreme (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) (v : Q3) (hv : v∈vs) :
    Extreme (Body (K:=K) vs) (liftQ v) := by
  obtain ⟨i,hi,he⟩ := pointAt_index_of_mem vs v hv
  obtain ⟨f,hf,hfi⟩ := hullFacets_vertex_index_covered vs fs hscan i hi
  have ht := returned_triangle_corners_extreme (K:=K) vs fs hscan f hf
  rcases hfi with h | h | h
  · rw [h] at he
    simpa only [he] using ht.1
  · rw [h] at he
    simpa only [he] using ht.2.1
  · rw [h] at he
    simpa only [he] using ht.2.2

/-- Exact vertex-list interpretation, in both directions, for the actual
accepted hull. This uses ordinary extreme-point semantics, not a checker label. -/
theorem hullFacets_extreme_iff_listed (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) (p : Point3 K) :
    Extreme (Body vs) p ↔ VertexSet vs p := by
  constructor
  · intro he
    exact extreme_hull_generator _ p he.1 he
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
    exact hullFacets_listed_extreme vs fs hscan v hv

end ConvexUnfolding.HullVertices
