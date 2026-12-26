module

public import ConvexUnfolding.Input.HullDimension

/-!
# Genuine segment faces and the sides of returned triangular facets

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
-/

@[expose] public section
namespace ConvexUnfolding.TriangleEdges

open Lean.Grind Std RationalArea SupportingFaces FiniteHullGenerators
  RationalTriangleTransfer BinaryTarget ExtremeHull HullVertices HullDimension

attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- The ordinary closed line segment, independently of facet labels. -/
def InSegment (a b p : Point3 K) : Prop :=
  ∃u v : K, 0≤u ∧ 0≤v ∧ u+v=1 ∧ p=mix u v a b

/-- A nondegenerate segment that is a convex face of the body. -/
def SegmentFace (C : Point3 K → Prop) (a b : Point3 K) : Prop :=
  a≠b ∧ IsFace C (InSegment a b)

/-- Equality of affine combinations in a noncollinear triangle gives equality
of all three barycentric coefficients, without positivity assumptions. -/
theorem triangleCombination_unique (a b c : Point3 K)
    (α β γ α' β' γ' : K) (hn : ¬Collinear a b c)
    (hs : α+β+γ=1) (hs' : α'+β'+γ'=1)
    (he : triangleCombination a b c α β γ=triangleCombination a b c α' β' γ') :
    α=α' ∧ β=β' ∧ γ=γ' := by
  have hx := congrArg Point3.x he
  have hy := congrArg Point3.y he
  have hz := congrArg Point3.z he
  simp only [triangleCombination] at hx hy hz
  have hd : triangleCombination a b c (α-α'+1) (β-β') (γ-γ')=a := by
    apply point_ext <;> unfold triangleCombination <;> grind
  have hh := triangleCombination_at_first a b c _ _ _ hn (by grind) hd
  exact ⟨by grind,by grind,by grind⟩

theorem inSegment_symm (a b p : Point3 K) : InSegment a b p ↔ InSegment b a p := by
  constructor
  · rintro ⟨u,v,hu,hv,hs,he⟩
    refine ⟨v,u,hv,hu,by grind,?_⟩
    rw [he]
    apply point_ext <;> unfold mix <;> grind
  · rintro ⟨u,v,hu,hv,hs,he⟩
    refine ⟨v,u,hv,hu,by grind,?_⟩
    rw [he]
    apply point_ext <;> unfold mix <;> grind

theorem inSegment_left (a b : Point3 K) : InSegment a b a :=
  ⟨1,0,by grind,by grind,by grind,(mix_zero_right a b).symm⟩

theorem inSegment_right (a b : Point3 K) : InSegment a b b :=
  ⟨0,1,by grind,by grind,by grind,(mix_zero_left a b).symm⟩

theorem segment_convex (a b : Point3 K) : IsConvex (InSegment a b) := by
  intro p q u v hp hq hu hv huv
  obtain ⟨α,β,hα,hβ,hs,he⟩ := hp
  obtain ⟨α',β',hα',hβ',hs',he'⟩ := hq
  have h1 := OrderedRing.mul_nonneg hu hα
  have h2 := OrderedRing.mul_nonneg hv hα'
  have h3 := OrderedRing.mul_nonneg hu hβ
  have h4 := OrderedRing.mul_nonneg hv hβ'
  refine ⟨u*α+v*α',u*β+v*β',by grind,by grind,by grind,?_⟩
  rw [he,he']
  apply point_ext <;> unfold mix <;> grind

theorem segment_in_triangle (a b c p : Point3 K) (h : InSegment a b p) :
    InTriangle a b c p := by
  obtain ⟨u,v,hu,hv,hs,he⟩ := h
  refine ⟨u,v,0,hu,hv,by grind,by grind,?_⟩
  rw [he]
  apply point_ext <;> unfold mix triangleCombination <;> grind

private theorem positive_mix_zero (u v x y : K) (hu : 0<u) (hv : 0<v)
    (hx : 0≤x) (hy : 0≤y) (he : u*x+v*y=0) : x=0 ∧ y=0 := by
  have hux := OrderedRing.mul_nonneg (Preorder.le_of_lt hu) hx
  have hvy := OrderedRing.mul_nonneg (Preorder.le_of_lt hv) hy
  have hux0 : u*x=0 := by grind
  have hvy0 : v*y=0 := by grind
  constructor
  · rcases Field.of_mul_eq_zero hux0 with h | h
    · grind
    · exact h
  · rcases Field.of_mul_eq_zero hvy0 with h | h
    · grind
    · exact h

/-- A side of a noncollinear triangle is a face by the independent convex
segment property. No edge enumeration is used in the proof. -/
theorem triangle_side_isFace (a b c : Point3 K) (hn : ¬Collinear a b c) :
    IsFace (InTriangle a b c) (InSegment a b) := by
  refine ⟨fun p hp => segment_in_triangle a b c p hp,segment_convex a b,?_⟩
  intro x y u v hx hy hu hv huv hseg
  obtain ⟨α,β,γ,hα,hβ,hγ,hs,hx⟩ := hx
  obtain ⟨α',β',γ',hα',hβ',hγ',hs',hy⟩ := hy
  obtain ⟨s,t,hs0,ht0,hst,he⟩ := hseg
  have hc : triangleCombination a b c (u*α+v*α') (u*β+v*β') (u*γ+v*γ') =
      triangleCombination a b c s t 0 := by
    calc
      triangleCombination a b c (u*α+v*α') (u*β+v*β') (u*γ+v*γ') =
          mix u v (triangleCombination a b c α β γ) (triangleCombination a b c α' β' γ') := by
        apply point_ext <;> unfold triangleCombination mix <;> grind
      _ = mix s t a b := by rw [←hx,←hy]; exact he
      _ = triangleCombination a b c s t 0 := by
        apply point_ext <;> unfold triangleCombination mix <;> grind
  have hweights := triangleCombination_unique a b c _ _ _ s t 0 hn (by grind) (by grind) hc
  have hg := positive_mix_zero u v γ γ' hu hv hγ hγ' hweights.2.2
  constructor
  · refine ⟨α,β,hα,hβ,by grind,?_⟩
    rw [hx]
    apply point_ext <;> unfold triangleCombination mix <;> grind
  · refine ⟨α',β',hα',hβ',by grind,?_⟩
    rw [hy]
    apply point_ext <;> unfold triangleCombination mix <;> grind

theorem isFace_congr (C F G : Point3 K → Prop) (h : ∀p, F p ↔ G p)
    (hf : IsFace C F) : IsFace C G := by
  refine ⟨fun p hp => hf.subset p ((h p).mpr hp),?_,?_⟩
  · intro p q u v hp hq hu hv huv
    exact (h _).mp (hf.convex p q u v ((h p).mpr hp) ((h q).mpr hq) hu hv huv)
  · intro p q u v hp hq hu hv huv he
    have hh := hf.segment p q u v hp hq hu hv huv ((h _).mpr he)
    exact ⟨(h p).mp hh.1,(h q).mp hh.2⟩

/-- Faces of faces are faces, proved directly from the ordinary segment property. -/
theorem isFace_trans (C F G : Point3 K → Prop) (hf : IsFace C F) (hg : IsFace F G) :
    IsFace C G := by
  refine ⟨fun p hp => hf.subset p (hg.subset p hp),hg.convex,?_⟩
  intro p q u v hp hq hu hv huv he
  have hF := hf.segment p q u v hp hq hu hv huv (hg.subset _ he)
  exact hg.segment p q u v hF.1 hF.2 hu hv huv he

/-- Every triangle returned by the actual hull scan is an independent convex face. -/
theorem returned_triangle_isFace (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) (f : FacetLabel) (hf : f∈fs) :
    IsFace (Body (K:=K) vs)
      (InTriangle (liftQ (pointAt vs f.a)) (liftQ (pointAt vs f.b)) (liftQ (pointAt vs f.c))) := by
  obtain ⟨n,d,hs⟩ := returned_strict_support (K:=K) vs fs hscan f hf
  have hface := exposed_isFace _ n d (strictTriangleSupport_vertex_halfspace _ _ _ _ _ _ hs)
  exact isFace_congr _ _ _ (exposed_iff_triangle _ _ _ _ _ _ hs) hface

/-- The three sides of every returned triangle are genuine nondegenerate
segment faces of the independent whole convex body. -/
theorem returned_triangle_sides (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) (f : FacetLabel) (hf : f∈fs) :
    SegmentFace (Body (K:=K) vs) (liftQ (pointAt vs f.a)) (liftQ (pointAt vs f.b)) ∧
    SegmentFace (Body (K:=K) vs) (liftQ (pointAt vs f.a)) (liftQ (pointAt vs f.c)) ∧
    SegmentFace (Body (K:=K) vs) (liftQ (pointAt vs f.b)) (liftQ (pointAt vs f.c)) := by
  let a : Point3 K := liftQ (pointAt vs f.a)
  let b : Point3 K := liftQ (pointAt vs f.b)
  let c : Point3 K := liftQ (pointAt vs f.c)
  have hn : ¬Collinear a b c := by
    intro h
    exact hullFacets_noncollinear vs fs hscan f hf ((collinear_lift (K:=K) _ _ _).mp h)
  have hd := BinaryTarget.noncollinear_distinct a b c hn
  have hface : IsFace (Body vs) (InTriangle a b c) := returned_triangle_isFace vs fs hscan f hf
  have hbcFace : IsFace (Body vs) (InTriangle b c a) :=
    isFace_congr _ _ _ (fun p => (inTriangle_cycle a b c p).symm) hface
  have hcaFace : IsFace (Body vs) (InTriangle c a b) :=
    isFace_congr _ _ _ (fun p => (inTriangle_cycle b c a p).symm) hbcFace
  have hbcN : ¬Collinear b c a := fun h => hn ((BinaryTarget.collinear_cycle a b c).mp h)
  have hcaN : ¬Collinear c a b := fun h => hbcN ((BinaryTarget.collinear_cycle b c a).mp h)
  refine ⟨⟨hd.1,isFace_trans _ _ _ hface (triangle_side_isFace a b c hn)⟩,?_,
    ⟨hd.2.2,isFace_trans _ _ _ hbcFace (triangle_side_isFace b c a hbcN)⟩⟩
  refine ⟨hd.2.1,?_⟩
  exact isFace_congr _ _ _ (inSegment_symm c a)
    (isFace_trans _ _ _ hcaFace (triangle_side_isFace c a b hcaN))

/-- Deduplication and lexicographic sorting preserve exactly the facet-side labels. -/
theorem mem_edgeLabels_iff (fs : List FacetLabel) (e : EdgeLabel) :
    e∈edgeLabels fs ↔ ∃f, f∈fs ∧ (e=(f.a,f.b) ∨ e=(f.a,f.c) ∨ e=(f.b,f.c)) := by
  simp [edgeLabels,mem_unique,edgeOccurrences]

/-- Every actual sorted edge label denotes a genuine segment face. The result
refers to independent geometric face semantics, not adjacency declarations. -/
theorem edgeLabels_segmentFace (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) (e : EdgeLabel) (he : e∈edgeLabels fs) :
    SegmentFace (Body (K:=K) vs) (liftQ (pointAt vs e.1)) (liftQ (pointAt vs e.2)) := by
  obtain ⟨f,hf,h⟩ := (mem_edgeLabels_iff fs e).mp he
  have hs := returned_triangle_sides (K:=K) vs fs hscan f hf
  rcases h with rfl | rfl | rfl
  · exact hs.1
  · exact hs.2.1
  · exact hs.2.2

end ConvexUnfolding.TriangleEdges
