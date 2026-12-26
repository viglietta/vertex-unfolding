module

public import ConvexUnfolding.Input.ExposedEdgeSoundness

/-!
# Completeness of actual sorted edges for independent exposed segments

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
-/

@[expose] public section
namespace ConvexUnfolding.ExposedEdgeCompleteness

open Lean.Grind Std RationalArea SupportingFaces FiniteHullGenerators
  RationalTriangleTransfer BinaryTarget ExtremeHull HullVertices HullDimension
  TriangleEdges FinitePlanePerturb ExposedSegments ExposedEdgeSoundness
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- A linear functional constant at both segment endpoints is constant throughout. -/
theorem segment_functional (a b p n : Point3 K) (hs : InSegment a b p)
    (he : dot n b=dot n a) : dot n p=dot n a := by
  obtain ⟨u,v,hu,hv,huv,rfl⟩ := hs
  rw [dot_mix,he]
  grind

/-- Every independent exposed segment extends to a returned triangular facet.
The proof rotates its supporting plane about the segment until the first new
finite vertex is reached. Full dimension keeps the rotated normal nonzero. -/
theorem exposedSegment_in_returned_triangle (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) (a b : Point3 K)
    (hedge : ExposedSegment (VertexSet vs) a b) :
    ∃f, f∈fs ∧
      InTriangle (liftQ (pointAt vs f.a)) (liftQ (pointAt vs f.b)) (liftQ (pointAt vs f.c)) a ∧
      InTriangle (liftQ (pointAt vs f.a)) (liftQ (pointAt vs f.b)) (liftQ (pointAt vs f.c)) b := by
  classical
  obtain ⟨hab,n,d,hn,hs,he⟩ := hedge
  have ha := (he a).mpr (inSegment_left a b)
  have hb := (he b).mpr (inSegment_right a b)
  have hfull := hullFacets_fullDimensional (K:=K) vs fs hscan
  obtain ⟨c,hc,houtside⟩ := fullDimensional_not_in_plane _ hfull n a hn
  have hu : fieldSub b a≠fieldZero := by
    intro hz
    have hx := congrArg Point3.x hz
    have hy := congrArg Point3.y hz
    have hz' := congrArg Point3.z hz
    apply hab
    apply point_ext <;> unfold fieldSub fieldZero at * <;> grind
  have hcNoncollinear : ¬Collinear a b c := by
    intro hcol
    have hh := collinear_functional a b c n hab hcol (by rw [ha.2,hb.2])
    apply houtside
    rw [dot_fieldSub,hh]
    grind
  let m0 := fieldCross (fieldSub b a) (fieldSub c a)
  have hm0 : m0≠fieldZero := fun h => hcNoncollinear ((collinear_iff_fieldCross_zero a b c).mpr h)
  obtain ⟨x,hx,hxne⟩ := fullDimensional_not_in_plane _ hfull m0 a hm0
  obtain ⟨q,hq,hqx⟩ := (vertexSet_iff vs x).mp hx
  obtain ⟨m,hmu,hmw,hpos⟩ : ∃m : Point3 K,
      dot m (fieldSub b a)=0 ∧ dot m (fieldSub c a)=0 ∧
      ∃q, q∈vs ∧ 0<dot m (fieldSub (liftQ q) a) := by
    by_cases hpos : 0<dot m0 (fieldSub x a)
    · refine ⟨m0,cross_dot_left _ _,cross_dot_right _ _,q,hq,?_⟩
      simpa only [hqx] using hpos
    · refine ⟨fieldScale (-1) m0,?_,?_,q,hq,?_⟩
      · rw [dot_fieldScale,cross_dot_left]
        grind
      · rw [dot_fieldScale,cross_dot_right]
        grind
      · rw [dot_fieldScale,←hqx]
        grind
  have hma : dot m (fieldSub a a)=0 := by unfold dot fieldSub; grind
  have hmb : dot m b=dot m a := by rw [dot_fieldSub] at hmu; grind
  obtain ⟨τ,hτ,hbound,q,hq,hqt,hqzero⟩ := rotate_to_contact vs
    (fun q => dot n (liftQ q)-d) (fun q => dot m (fieldSub (liftQ q) a))
    (by intro q hq; have hh := hs _ (vertexSet_of_mem vs q hq); grind)
    (by
      intro q hq ht
      have hh := hs _ (vertexSet_of_mem vs q hq)
      have hne : dot n (liftQ q)≠d := by
        intro hz
        have hseg := (he (liftQ q)).mp ⟨Hull.point (vertexSet_of_mem vs q hq),hz⟩
        have hmzero := segment_functional a b (liftQ q) m hseg hmb
        rw [dot_fieldSub,hmzero] at ht
        grind
      grind)
    hpos
  let N := fieldAdd n (fieldScale τ m)
  let D := d+τ*dot m a
  have hscore (p : Point3 K) :
      dot N p-D=(dot n p-d)+τ*dot m (fieldSub p a) := by
    dsimp [N,D]
    rw [dot_fieldAdd,dot_fieldScale,dot_fieldSub]
    grind
  have hN : N≠fieldZero := by
    intro hzero
    have heq : dot N (fieldSub c a)=dot n (fieldSub c a) := by
      dsimp [N]
      rw [dot_fieldAdd,dot_fieldScale,hmw]
      grind
    rw [hzero] at heq
    unfold dot fieldZero at heq
    apply houtside
    unfold dot
    grind
  have hNa : dot N a=D := by have hh := hscore a; rw [ha.2,hma] at hh; grind
  have hNb : dot N b=D := by have hh := hscore b; rw [hb.2,hmu] at hh; grind
  have hNq : dot N (liftQ q)=D := by have hh := hscore (liftQ q); grind
  have hhalf (v : Q3) (hv : v∈vs) : dot N (liftQ v)≤D := by
    have hh := hscore (liftQ v)
    have hb := hbound v hv
    grind
  have hnc : ¬Collinear a b (liftQ q) := by
    intro hc
    have hh := collinear_functional a b (liftQ q) m hab hc hmb
    rw [dot_fieldSub,hh] at hqt
    grind
  obtain ⟨f,hf,hfe⟩ := hullFacets_complete_over_field vs fs hscan N D hN hhalf
    a b (liftQ q) ⟨ha.1,hNa⟩ ⟨hb.1,hNb⟩
    ⟨Hull.point (vertexSet_of_mem vs q hq),hNq⟩ hnc
  exact ⟨f,hf,(hfe a).mp ⟨ha.1,hNa⟩,(hfe b).mp ⟨hb.1,hNb⟩⟩

/-- Restriction of an extreme point to a subset containing it preserves extremality. -/
theorem extreme_restrict (C D : Point3 K → Prop) (p : Point3 K)
    (hsub : ∀q, D q → C q) (hp : D p) (he : Extreme C p) : Extreme D p := by
  refine ⟨hp,?_⟩
  intro x y u v hx hy hu hv hs hm
  exact he.2 x y u v (hsub x hx) (hsub y hy) hu hv hs hm

/-- An extreme point of the body lying in a returned facet is one of the
facet's three actual corners, including arbitrary nonrational input points. -/
theorem extreme_in_returned_triangle_corner (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) (f : FacetLabel) (hf : f∈fs) (p : Point3 K)
    (he : Extreme (Body vs) p)
    (hp : InTriangle (liftQ (pointAt vs f.a)) (liftQ (pointAt vs f.b)) (liftQ (pointAt vs f.c)) p) :
    Corners (liftQ (pointAt vs f.a)) (liftQ (pointAt vs f.b)) (liftQ (pointAt vs f.c)) p := by
  let a : Point3 K := liftQ (pointAt vs f.a)
  let b : Point3 K := liftQ (pointAt vs f.b)
  let c : Point3 K := liftQ (pointAt vs f.c)
  have hph : Hull (Corners a b c) p := (triangle_hull_iff_barycentric a b c p).mpr hp
  have hface := returned_triangle_isFace (K:=K) vs fs hscan f hf
  have hsub (q : Point3 K) (hq : Hull (Corners a b c) q) : Body vs q :=
    hface.subset q ((triangle_hull_iff_barycentric a b c q).mp hq)
  exact extreme_hull_generator _ p hph (extreme_restrict _ _ p hsub hph he)

/-- Every independent exposed segment is represented by an actual deduplicated
and sorted edge label. Endpoints are unordered geometrically. -/
theorem exposedSegment_has_edgeLabel (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) (a b : Point3 K)
    (hedge : ExposedSegment (VertexSet vs) a b) :
    ∃e : EdgeLabel, e∈edgeLabels fs ∧
      ((a=liftQ (pointAt vs e.1) ∧ b=liftQ (pointAt vs e.2)) ∨
       (a=liftQ (pointAt vs e.2) ∧ b=liftQ (pointAt vs e.1))) := by
  have he := exposedSegment_endpoints_extreme _ a b hedge
  obtain ⟨f,hf,ha,hb⟩ := exposedSegment_in_returned_triangle vs fs hscan a b hedge
  have ha' := extreme_in_returned_triangle_corner vs fs hscan f hf a he.1 ha
  have hb' := extreme_in_returned_triangle_corner vs fs hscan f hf b he.2 hb
  have hab := hedge.1
  have habLabel : (f.a,f.b)∈edgeLabels fs :=
    (mem_edgeLabels_iff fs _).mpr ⟨f,hf,Or.inl rfl⟩
  have hacLabel : (f.a,f.c)∈edgeLabels fs :=
    (mem_edgeLabels_iff fs _).mpr ⟨f,hf,Or.inr (Or.inl rfl)⟩
  have hbcLabel : (f.b,f.c)∈edgeLabels fs :=
    (mem_edgeLabels_iff fs _).mpr ⟨f,hf,Or.inr (Or.inr rfl)⟩
  rcases ha' with ha' | ha' | ha' <;> rcases hb' with hb' | hb' | hb'
  · exact False.elim (hab (ha'.trans hb'.symm))
  · exact ⟨(f.a,f.b),habLabel,Or.inl ⟨ha',hb'⟩⟩
  · exact ⟨(f.a,f.c),hacLabel,Or.inl ⟨ha',hb'⟩⟩
  · exact ⟨(f.a,f.b),habLabel,Or.inr ⟨ha',hb'⟩⟩
  · exact False.elim (hab (ha'.trans hb'.symm))
  · exact ⟨(f.b,f.c),hbcLabel,Or.inl ⟨ha',hb'⟩⟩
  · exact ⟨(f.a,f.c),hacLabel,Or.inr ⟨ha',hb'⟩⟩
  · exact ⟨(f.b,f.c),hbcLabel,Or.inr ⟨ha',hb'⟩⟩
  · exact False.elim (hab (ha'.trans hb'.symm))

/-- Exact geometric interpretation of the computed edge list, in both
directions, for arbitrary endpoints in the ambient ordered field. -/
theorem exposedSegment_iff_edgeLabel (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) (a b : Point3 K) :
    ExposedSegment (VertexSet vs) a b ↔
    ∃e : EdgeLabel, e∈edgeLabels fs ∧
      ((a=liftQ (pointAt vs e.1) ∧ b=liftQ (pointAt vs e.2)) ∨
       (a=liftQ (pointAt vs e.2) ∧ b=liftQ (pointAt vs e.1))) := by
  constructor
  · exact exposedSegment_has_edgeLabel vs fs hscan a b
  · rintro ⟨e,he,hend⟩
    have hg := edgeLabels_exposedSegment (K:=K) vs fs hscan e he
    rcases hend with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hg
    · exact (exposedSegment_symm _ _ _).mp hg

end ConvexUnfolding.ExposedEdgeCompleteness
