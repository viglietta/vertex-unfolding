module

public import ConvexUnfolding.Input.ExposedSegments

/-!
# Actual sorted edge labels are independently exposed edges

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
-/

@[expose] public section
namespace ConvexUnfolding.ExposedEdgeSoundness

open Lean.Grind Std RationalArea SupportingFaces FiniteHullGenerators
  RationalTriangleTransfer BinaryTarget ExtremeHull HullVertices HullDimension
  TriangleEdges FinitePlanePerturb ExposedSegments
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem vertexSet_iff (vs : List Q3) (p : Point3 K) :
    VertexSet vs p ↔ ∃q, q∈vs ∧ p=liftQ q := by
  constructor
  · rintro ⟨q,hq,hp⟩
    obtain ⟨v,hv,hvq⟩ := List.mem_map.mp hq
    exact ⟨v,hv,by rw [←hvq] at hp; exact hp⟩
  · rintro ⟨q,hq,hp⟩
    exact ⟨supportPoint q,List.mem_map.mpr ⟨q,hq,rfl⟩,hp⟩

theorem vertexSet_of_mem (vs : List Q3) (q : Q3) (hq : q∈vs) :
    VertexSet (K:=K) vs (liftQ q) := (vertexSet_iff vs _).mpr ⟨q,hq,rfl⟩

/-- A side of a strictly supported triangle in a finite rational hull is itself
exposed. The proof constructs a small perturbation of the existing normal;
strict rows stay strict and the third triangle corner becomes strict. -/
theorem strict_triangle_side_exposed (vs : List Q3) (a b c n : Point3 K) (d : K)
    (hnc : ¬Collinear a b c)
    (hs : StrictTriangleSupport (VertexSet vs) a b c n d) :
    ExposedSegment (VertexSet vs) a b := by
  classical
  have hab := (BinaryTarget.noncollinear_distinct a b c hnc).1
  have hcross : fieldCross (fieldSub b a) (fieldSub c a)≠fieldZero :=
    fun h => hnc ((collinear_iff_fieldCross_zero a b c).mpr h)
  obtain ⟨m,hmb,hmc⟩ := functional_two_values (fieldSub b a) (fieldSub c a) hcross (0:K) (-1)
  have hma : dot m (fieldSub a a)=0 := by unfold dot fieldSub; grind
  have hold (p : Point3 K) (hp : VertexSet vs p) :
      dot n p=d ↔ p=a ∨ p=b ∨ p=c := by
    constructor
    · intro he
      by_cases h : Corners a b c p
      · exact h
      · have hh := hs.strict_other p hp h
        grind
    · intro h
      rcases h with rfl | rfl | rfl
      · exact hs.plane_a
      · exact hs.plane_b
      · exact hs.plane_c
  have hhalf := strictTriangleSupport_vertex_halfspace _ _ _ _ _ _ hs
  obtain ⟨ε,hε,hperturb⟩ := small_preserves_zero_set vs
    (fun q => dot n (liftQ q)-d) (fun q => dot m (fieldSub (liftQ q) a))
    (by intro q hq; have hh := hhalf _ (vertexSet_of_mem vs q hq); grind)
    (by
      intro q hq he
      have hz : dot n (liftQ q)=d := by grind
      rcases (hold _ (vertexSet_of_mem vs q hq)).mp hz with ha | hb | hc
      · rw [ha,hma]; exact Std.le_refl _
      · rw [hb,hmb]; exact Std.le_refl _
      · rw [hc,hmc]; grind)
  let N := fieldAdd n (fieldScale ε m)
  let D := d+ε*dot m a
  have hscore (p : Point3 K) :
      dot N p-D=(dot n p-d)+ε*dot m (fieldSub p a) := by
    dsimp [N,D]
    rw [dot_fieldAdd,dot_fieldScale,dot_fieldSub]
    grind
  have hNa : dot N a-D=0 := by rw [hscore,hs.plane_a,hma]; grind
  have hNc : dot N c-D= -ε := by rw [hscore,hs.plane_c,hmc]; grind
  have hN : N≠fieldZero := by
    intro hzero
    rw [hzero] at hNa hNc
    unfold dot fieldZero at hNa hNc
    grind
  apply exposedSegment_of_zero_set (VertexSet vs) a b N D hab hs.corner_a hs.corner_b hN
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := (vertexSet_iff vs p).mp hp
    have hh := (hperturb q hq).1
    have he := hscore (liftQ q)
    grind
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := (vertexSet_iff vs p).mp hp
    have hh := (hperturb q hq).2
    constructor
    · intro he
      have hz : (dot n (liftQ q)-d)+ε*dot m (fieldSub (liftQ q) a)=0 := by
        have ht := hscore (liftQ q)
        grind
      obtain ⟨hs0,ht0⟩ := hh.mp hz
      have hs0' : dot n (liftQ q)=d := by grind
      rcases (hold _ (vertexSet_of_mem vs q hq)).mp hs0' with ha | hb | hc
      · exact Or.inl ha
      · exact Or.inr hb
      · rw [hc,hmc] at ht0
        have hf : False := by grind
        exact hf.elim
    · intro he
      have hz : (dot n (liftQ q)-d)+ε*dot m (fieldSub (liftQ q) a)=0 := by
        apply hh.mpr
        rcases he with ha | hb
        · rw [ha,hs.plane_a,hma]
          constructor <;> grind
        · rw [hb,hs.plane_b,hmb]
          constructor <;> grind
      have ht := hscore (liftQ q)
      grind

/-- Exposed-segment geometry is unchanged by endpoint exchange. -/
theorem exposedSegment_symm (S : Point3 K → Prop) (a b : Point3 K) :
    ExposedSegment S a b ↔ ExposedSegment S b a := by
  constructor <;> rintro ⟨hab,n,d,hn,hs,he⟩
  · exact ⟨Ne.symm hab,n,d,hn,hs,fun p => (he p).trans (inSegment_symm a b p)⟩
  · exact ⟨Ne.symm hab,n,d,hn,hs,fun p => (he p).trans (inSegment_symm b a p)⟩

/-- Every actual triangle side is exposed by a constructed, nonzero normal. -/
theorem returned_triangle_exposed_sides (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) (f : FacetLabel) (hf : f∈fs) :
    ExposedSegment (VertexSet (K:=K) vs) (liftQ (pointAt vs f.a)) (liftQ (pointAt vs f.b)) ∧
    ExposedSegment (VertexSet (K:=K) vs) (liftQ (pointAt vs f.a)) (liftQ (pointAt vs f.c)) ∧
    ExposedSegment (VertexSet (K:=K) vs) (liftQ (pointAt vs f.b)) (liftQ (pointAt vs f.c)) := by
  let a : Point3 K := liftQ (pointAt vs f.a)
  let b : Point3 K := liftQ (pointAt vs f.b)
  let c : Point3 K := liftQ (pointAt vs f.c)
  have hn : ¬Collinear a b c := by
    intro h
    exact hullFacets_noncollinear vs fs hscan f hf ((collinear_lift (K:=K) _ _ _).mp h)
  obtain ⟨n,d,hs⟩ := returned_strict_support (K:=K) vs fs hscan f hf
  have hsb : StrictTriangleSupport (VertexSet vs) b c a n d := by
    refine ⟨hs.corner_b,hs.corner_c,hs.corner_a,hs.plane_b,hs.plane_c,hs.plane_a,?_⟩
    intro p hp hnot
    apply hs.strict_other p hp
    intro h
    apply hnot
    rcases h with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hsc : StrictTriangleSupport (VertexSet vs) c a b n d := by
    refine ⟨hs.corner_c,hs.corner_a,hs.corner_b,hs.plane_c,hs.plane_a,hs.plane_b,?_⟩
    intro p hp hnot
    apply hs.strict_other p hp
    intro h
    apply hnot
    rcases h with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  have hnb : ¬Collinear b c a := fun h => hn ((BinaryTarget.collinear_cycle a b c).mp h)
  have hnc : ¬Collinear c a b := fun h => hnb ((BinaryTarget.collinear_cycle b c a).mp h)
  exact ⟨strict_triangle_side_exposed vs a b c n d hn hs,
    (exposedSegment_symm _ c a).mp (strict_triangle_side_exposed vs c a b n d hnc hsc),
    strict_triangle_side_exposed vs b c a n d hnb hsb⟩

/-- The literal deduplicated and sorted edge extraction is sound for ordinary
supporting-plane exposed edges in every ordered extension. -/
theorem edgeLabels_exposedSegment (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) (e : EdgeLabel) (he : e∈edgeLabels fs) :
    ExposedSegment (VertexSet (K:=K) vs) (liftQ (pointAt vs e.1)) (liftQ (pointAt vs e.2)) := by
  obtain ⟨f,hf,h⟩ := (mem_edgeLabels_iff fs e).mp he
  have hs := returned_triangle_exposed_sides (K:=K) vs fs hscan f hf
  rcases h with rfl | rfl | rfl
  · exact hs.1
  · exact hs.2.1
  · exact hs.2.2

end ConvexUnfolding.ExposedEdgeSoundness
