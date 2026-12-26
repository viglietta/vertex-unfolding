module

public import ConvexUnfolding.Input.EdgeNormalCone

/-!
# Unique actual facets and nonzero supporting normals

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
-/

@[expose] public section
namespace ConvexUnfolding.HullFacetUniqueness

open Lean.Grind Std RationalArea SupportingFaces FiniteHullGenerators
  RationalTriangleTransfer BinaryTarget ExtremeHull HullVertices HullDimension
  TriangleEdges ExposedSegments ExposedEdgeSoundness ExposedEdgeCompleteness
  HullEdgeIncidence MeshHullGeometry HullDimensionConverse EdgeNormalCone
attribute [local instance] Semiring.natCast Ring.intCast

/-- The actual nested increasing-triple enumeration has no duplicate labels. -/
theorem candidates_nodup (n : Nat) : (candidates n).Nodup := by
  unfold candidates
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a ha
    apply List.pairwise_flatMap.mpr
    constructor
    · intro b hb
      apply List.pairwise_map.mpr
      apply ((List.nodup_range (n:=n)).filter _).imp
      intro x y hxy he
      exact hxy (congrArg FacetLabel.c he)
    · apply (List.nodup_range (n:=n)).imp
      intro b c hbc x hx y hy he
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
      exact hbc (congrArg FacetLabel.b he)
  · apply (List.nodup_range (n:=n)).imp
    intro a b hab x hx y hy he
    obtain ⟨c,hc,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨d,hd,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    exact hab (congrArg FacetLabel.a he)

/-- A successful actual hull scan returns a duplicate-free facet list. -/
theorem hullFacets_nodup (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) : fs.Nodup := by
  unfold hullFacets at hscan
  split at hscan
  next =>
    dsimp at hscan
    split at hscan
    next =>
      cases Option.some.inj hscan
      exact (candidates_nodup vs.length).filter _
    next => simp at hscan
  next => simp at hscan

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- A strictly supported noncollinear triangle of a full-dimensional body
cannot have a zero supporting normal. -/
theorem strictTriangleSupport_normal_nonzero (S : Point3 K → Prop)
    (hfull : FullDimensional S) (a b c n : Point3 K) (d : K)
    (hnc : ¬Collinear a b c) (hs : StrictTriangleSupport S a b c n d) : n≠fieldZero := by
  let m := fieldCross (fieldSub b a) (fieldSub c a)
  have hm : m≠fieldZero := fun h => hnc ((collinear_iff_fieldCross_zero a b c).mpr h)
  obtain ⟨p,hp,hne⟩ := fullDimensional_not_in_plane S hfull m a hm
  have hnot : ¬Corners a b c p := by
    intro hh
    rcases hh with hh | hh | hh
    · rw [hh] at hne
      apply hne
      unfold dot fieldSub
      grind
    · exact hne (hh ▸ cross_dot_left _ _)
    · exact hne (hh ▸ cross_dot_right _ _)
  have hstrict := hs.strict_other p hp hnot
  have hplane := hs.plane_a
  intro hz
  rw [hz] at hstrict hplane
  unfold dot fieldZero at hstrict hplane
  grind

/-- Every returned facet has an actual nonzero strict supporting plane. -/
theorem returned_strict_support_nonzero (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) (f : FacetLabel) (hf : f∈fs) :
    ∃n : Point3 K, ∃d : K, n≠fieldZero ∧
      StrictTriangleSupport (VertexSet vs) (liftQ (pointAt vs f.a))
        (liftQ (pointAt vs f.b)) (liftQ (pointAt vs f.c)) n d := by
  obtain ⟨n,d,hs⟩ := returned_strict_support (K:=K) vs fs hscan f hf
  have hn : ¬Collinear (liftQ (K:=K) (pointAt vs f.a))
      (liftQ (pointAt vs f.b)) (liftQ (pointAt vs f.c)) :=
    fun h => hullFacets_noncollinear vs fs hscan f hf ((collinear_lift (K:=K) _ _ _).mp h)
  exact ⟨n,d,strictTriangleSupport_normal_nonzero _ (hullFacets_fullDimensional vs fs hscan)
    _ _ _ n d hn hs,hs⟩

/-- Returned facets with equal geometric triangles have identical original
sorted labels. No two labels denote one geometric facet. -/
theorem returned_facet_extensional (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) (f g : FacetLabel) (hf : f∈fs) (hg : g∈fs)
    (hset : ∀p : Point3 K,
      InTriangle (liftQ (pointAt vs f.a)) (liftQ (pointAt vs f.b)) (liftQ (pointAt vs f.c)) p ↔
      InTriangle (liftQ (pointAt vs g.a)) (liftQ (pointAt vs g.b)) (liftQ (pointAt vs g.c)) p) : f=g := by
  have hfc := (mem_candidates _ f).mp ((hullFacets_membership vs fs hscan f).mp hf).1
  have hgc := (mem_candidates _ g).mp ((hullFacets_membership vs fs hscan g).mp hg).1
  have hcorner (v : Nat) (hv : v<vs.length) : containsVertex f v=true ↔ containsVertex g v=true := by
    rw [←vertex_in_facet_iff_contains (K:=K) vs fs hscan f hf v hv,
      ←vertex_in_facet_iff_contains (K:=K) vs fs hscan g hg v hv]
    exact hset _
  have hfa := (hcorner f.a (by omega)).mp (by simp [containsVertex])
  have hfb := (hcorner f.b (by omega)).mp (by simp [containsVertex])
  have hfc' := (hcorner f.c hfc.2.2).mp (by simp [containsVertex])
  have hga := (hcorner g.a (by omega)).mpr (by simp [containsVertex])
  have hgb := (hcorner g.b (by omega)).mpr (by simp [containsVertex])
  have hgc' := (hcorner g.c hgc.2.2).mpr (by simp [containsVertex])
  simp only [containsVertex,decide_eq_true_eq] at hfa hfb hfc' hga hgb hgc'
  have ha : f.a=g.a := by omega
  have hb : f.b=g.b := by omega
  have hc : f.c=g.c := by omega
  cases f
  cases g
  simp_all

/-- Equality of exposed point sets under a nonzero normal scalar, when both
planes pass through the same anchor. -/
theorem exposed_normal_scale (S : Point3 K → Prop) (n n' a : Point3 K) (t : K)
    (ht : t≠0) (hn : n'=fieldScale t n) (p : Point3 K) :
    Exposed S n' (dot n' a) p ↔ Exposed S n (dot n a) p := by
  unfold Exposed
  rw [hn,dot_fieldScale,dot_fieldScale]
  constructor
  · rintro ⟨hp,he⟩
    refine ⟨hp,?_⟩
    have hz : t*(dot n p-dot n a)=0 := by grind
    rcases Field.of_mul_eq_zero hz with h | h
    · exact False.elim (ht h)
    · grind
  · rintro ⟨hp,he⟩
    exact ⟨hp,by rw [he]⟩

end ConvexUnfolding.HullFacetUniqueness
