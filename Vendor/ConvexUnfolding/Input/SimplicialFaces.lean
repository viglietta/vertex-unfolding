module

public import ConvexUnfolding.Input.ExtremeSeparation
public import ConvexUnfolding.Input.HullFacetUniqueness

/-!
# Independent simplicial supporting faces and literal zero-count validity

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0

The geometric hypotheses quantify over ordinary points, convex hulls, extreme
points and supporting planes. They contain no successful scan or candidate
enumeration field. The literal supporting-candidate zero count is derived.
-/

@[expose] public section
namespace ConvexUnfolding.SimplicialFaces

open Lean.Grind Std RationalArea SupportingFaces FiniteHullGenerators
  RationalTriangleTransfer BinaryTarget ExtremeHull HullVertices HullDimension
  TriangleEdges ExposedSegments ExposedEdgeSoundness ExposedEdgeCompleteness
  HullEdgeIncidence HullDimensionConverse HullFacetUniqueness
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem three_members_any {α : Type v} (ls : List α) (hl : ls.length=3)
    (a b c p : α) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (ha : a∈ls) (hb : b∈ls) (hc : c∈ls) (hp : p∈ls) : p=a ∨ p=b ∨ p=c := by
  rw [List.eq_getElem_of_length_eq_three ls hl] at ha hb hc hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb hc hp
  grind

/-- Every supplied generator is an ordinary extreme point of its hull. -/
def ExtremeGenerators (S : Point3 K → Prop) : Prop :=
  ∀p, S p → Extreme (Hull S) p

/-- Every two-dimensional nonzero supporting face is an ordinary noncollinear
triangle. Neither the corners nor the supporting normal are checker labels. -/
def TriangularSupportingFaces (S : Point3 K → Prop) : Prop :=
  ∀n : Point3 K, ∀d : K, n≠fieldZero →
    (∀p, S p → dot n p≤d) →
    (∃p q r, Exposed S n d p ∧ Exposed S n d q ∧ Exposed S n d r ∧
      ¬Collinear p q r) →
    ∃a b c, ¬Collinear a b c ∧ ∀p, Exposed S n d p ↔ InTriangle a b c p

/-- Independent full-dimensional simplicial finite-hull validity. -/
def SimplicialHull (vs : List Q3) : Prop :=
  vs.Nodup ∧ FullDimensional (VertexSet (K:=K) vs) ∧
    ExtremeGenerators (VertexSet (K:=K) vs) ∧
    TriangularSupportingFaces (VertexSet (K:=K) vs)

/-- An extreme point in a triangular supporting face is one of that face's
three corners, without any enumeration premise. -/
theorem exposed_extreme_corner (S : Point3 K → Prop) (n : Point3 K) (d : K)
    (a b c p : Point3 K) (htri : ∀q, Exposed S n d q ↔ InTriangle a b c q)
    (he : Extreme (Hull S) p) (hp : Exposed S n d p) : Corners a b c p := by
  have ht : Hull (Corners a b c) p :=
    (triangle_hull_iff_barycentric a b c p).mpr ((htri p).mp hp)
  have hsub (q : Point3 K) (hq : Hull (Corners a b c) q) : Hull S q :=
    ((htri q).mpr ((triangle_hull_iff_barycentric a b c q).mp hq)).1
  exact extreme_hull_generator _ p ht (extreme_restrict _ _ p hsub ht he)

theorem candidate_noncollinear (vs : List Q3) (f : FacetLabel)
    (hs : supporting vs f=true) :
    ¬Collinear (supportPoint (pointAt vs f.a))
      (supportPoint (pointAt vs f.b)) (supportPoint (pointAt vs f.c)) := by
  simp only [supporting,Bool.and_eq_true,decide_eq_true_eq] at hs
  have hn : sq3 (normal vs f)≠0 := hs.1
  intro hc
  have hz : normal vs f=⟨0,0,0⟩ := by
    apply supportPoint_injective
    apply point_ext
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2
  apply hn
  rw [hz]
  unfold sq3 dot3
  grind

theorem embed_le_iff (a b : Rat) : embed (K:=K) a≤embed b ↔ a≤b := by
  have h := embed_lt (K:=K) b a
  grind

/-- The actual Boolean supporting test gives a genuine nonzero plane. Its
zero rows are exactly the points on that plane, before any zero-count check. -/
theorem candidate_supporting_plane (vs : List Q3) (f : FacetLabel)
    (hs : supporting vs f=true) :
    ∃n : Point3 K, ∃d : K, n≠fieldZero ∧
      (∀q, q∈vs → dot n (liftQ q)≤d) ∧
      ∀q, dot n (liftQ q)=d ↔ dot3 (normal vs f) (sub3 q (pointAt vs f.a))=0 := by
  simp only [supporting,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hs
  have hsq : sq3 (normal vs f)≠0 := hs.1
  let n : Point3 K := liftQ (normal vs f)
  let d : K := dot n (liftQ (pointAt vs f.a))
  have hn : n≠fieldZero := by
    intro hz
    have hh : embed (K:=K) (sq3 (normal vs f))=0 := by
      unfold sq3
      rw [←dot_liftQ]
      change dot n n=0
      rw [hz]
      unfold dot fieldZero
      grind
    exact hsq ((embed_eq_zero _).mp hh)
  have hscore (q : Q3) : dot n (liftQ q)-d=
      embed (K:=K) (dot3 (normal vs f) (sub3 q (pointAt vs f.a))) := by
    dsimp [n,d]
    rw [dot_liftQ,dot_liftQ,←embed_sub,←dot3_difference]
  have hziff (q : Q3) : dot n (liftQ q)=d ↔
      dot3 (normal vs f) (sub3 q (pointAt vs f.a))=0 := by
    have hh := embed_eq_zero (K:=K) (dot3 (normal vs f) (sub3 q (pointAt vs f.a)))
    rw [←hscore] at hh
    grind
  rcases hs.2 with hpos | hneg
  · refine ⟨fieldScale (-1) n,-d,?_,?_,?_⟩
    · intro hz
      have hx := congrArg Point3.x hz
      have hy := congrArg Point3.y hz
      have hz' := congrArg Point3.z hz
      apply hn
      apply point_ext <;> unfold fieldScale fieldZero at * <;> grind
    · intro q hq
      have hh : 0≤dot3 (normal vs f) (sub3 q (pointAt vs f.a)) := by
        have hh := (List.all_eq_true.mp hpos) _ (List.mem_map.mpr ⟨q,hq,rfl⟩)
        exact of_decide_eq_true hh
      have he := (embed_le_iff (K:=K) 0 _).mpr hh
      rw [embed_zero,←hscore] at he
      rw [dot_fieldScale]
      grind
    · intro q
      rw [dot_fieldScale]
      have hh := hziff q
      grind
  · refine ⟨n,d,hn,?_,hziff⟩
    intro q hq
    have hh : dot3 (normal vs f) (sub3 q (pointAt vs f.a))≤0 := by
      have hh := (List.all_eq_true.mp hneg) _ (List.mem_map.mpr ⟨q,hq,rfl⟩)
      exact of_decide_eq_true hh
    have he := (embed_le_iff (K:=K) _ 0).mpr hh
    rw [embed_zero,←hscore] at he
    grind

/-- Under independent simpliciality and extremality, every zero point of an
actual supporting candidate is one of its three original corner points. -/
theorem candidate_zero_only (vs : List Q3)
    (hext : ExtremeGenerators (VertexSet (K:=K) vs))
    (htri : TriangularSupportingFaces (VertexSet (K:=K) vs))
    (f : FacetLabel) (hf : f∈candidates vs.length) (hs : supporting vs f=true) :
    ∀q, q∈vs → dot3 (normal vs f) (sub3 q (pointAt vs f.a))=0 →
      q=pointAt vs f.a ∨ q=pointAt vs f.b ∨ q=pointAt vs f.c := by
  have hi := (mem_candidates _ f).mp hf
  let A := pointAt vs f.a
  let B := pointAt vs f.b
  let C := pointAt vs f.c
  have hA : A∈vs := pointAt_mem vs f.a (by omega)
  have hB : B∈vs := pointAt_mem vs f.b (by omega)
  have hC : C∈vs := pointAt_mem vs f.c hi.2.2
  have hzA : dot3 (normal vs f) (sub3 A A)=0 := by unfold dot3 sub3; grind
  have hzB : dot3 (normal vs f) (sub3 B A)=0 := cross3_dot_left _ _
  have hzC : dot3 (normal vs f) (sub3 C A)=0 := cross3_dot_right _ _
  obtain ⟨n,d,hn,hhalf,hzero⟩ := candidate_supporting_plane (K:=K) vs f hs
  have hhalf' (p : Point3 K) (hp : VertexSet vs p) : dot n p≤d := by
    obtain ⟨q,hq,rfl⟩ := (vertexSet_iff vs p).mp hp
    exact hhalf q hq
  have expose (q : Q3) (hq : q∈vs)
      (hz : dot3 (normal vs f) (sub3 q A)=0) : Exposed (VertexSet vs) n d (liftQ q) :=
    ⟨Hull.point (vertexSet_of_mem vs q hq),(hzero q).mpr hz⟩
  have hnc : ¬Collinear (liftQ (K:=K) A) (liftQ B) (liftQ C) := by
    intro hh
    exact candidate_noncollinear vs f hs ((collinear_lift (K:=K) _ _ _).mp hh)
  obtain ⟨a,b,c,_,hface⟩ := htri n d hn hhalf'
    ⟨liftQ A,liftQ B,liftQ C,expose A hA hzA,expose B hB hzB,expose C hC hzC,hnc⟩
  have corner (q : Q3) (hq : q∈vs) (hz : dot3 (normal vs f) (sub3 q A)=0) :
      liftQ (K:=K) q∈[a,b,c] := by
    have hh := exposed_extreme_corner (VertexSet vs) n d a b c (liftQ q) hface
      (hext _ (vertexSet_of_mem vs q hq)) (expose q hq hz)
    simpa only [Corners,List.mem_cons,List.not_mem_nil,or_false] using hh
  have hdistinct := noncollinear_distinct (liftQ (K:=K) A) (liftQ B) (liftQ C) hnc
  intro q hq hz
  have hh := three_members_any [a,b,c] rfl (liftQ A) (liftQ B) (liftQ C) (liftQ q)
    hdistinct.1 hdistinct.2.1 hdistinct.2.2
    (corner A hA hzA) (corner B hB hzB) (corner C hC hzC) (corner q hq hz)
  rcases hh with hh | hh | hh
  · exact Or.inl (liftQ_injective _ _ hh)
  · exact Or.inr (Or.inl (liftQ_injective _ _ hh))
  · exact Or.inr (Or.inr (liftQ_injective _ _ hh))

/-- The literal zero-row counter equals three on every supporting candidate,
derived from geometric simpliciality and the duplicate-free vertex encoding. -/
theorem candidate_exactlyThreeZeros (vs : List Q3) (hnd : vs.Nodup)
    (hext : ExtremeGenerators (VertexSet (K:=K) vs))
    (htri : TriangularSupportingFaces (VertexSet (K:=K) vs))
    (f : FacetLabel) (hf : f∈candidates vs.length) (hs : supporting vs f=true) :
    exactlyThreeZeros vs f=true := by
  classical
  let a := pointAt vs f.a
  let b := pointAt vs f.b
  let c := pointAt vs f.c
  let zs := vs.filter (fun q => decide (dot3 (normal vs f) (sub3 q a)=0))
  have hi := (mem_candidates _ f).mp hf
  have ha : a∈vs := pointAt_mem vs f.a (by omega)
  have hb : b∈vs := pointAt_mem vs f.b (by omega)
  have hc : c∈vs := pointAt_mem vs f.c hi.2.2
  have hza : dot3 (normal vs f) (sub3 a a)=0 := by unfold dot3 sub3; grind
  have hzb : dot3 (normal vs f) (sub3 b a)=0 := cross3_dot_left _ _
  have hzc : dot3 (normal vs f) (sub3 c a)=0 := cross3_dot_right _ _
  have hsub : zs⊆[a,b,c] := by
    intro q hq
    obtain ⟨hqm,hqz⟩ := List.mem_filter.mp hq
    have hh := candidate_zero_only vs hext htri f hf hs q hqm (of_decide_eq_true hqz)
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using hh
  have hback : [a,b,c]⊆zs := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact List.mem_filter.mpr ⟨ha,by simp [hza]⟩
    · exact List.mem_filter.mpr ⟨hb,by simp [hzb]⟩
    · exact List.mem_filter.mpr ⟨hc,by simp [hzc]⟩
  have hd := noncollinear_distinct (supportPoint a) (supportPoint b) (supportPoint c)
    (candidate_noncollinear vs f hs)
  have hab : a≠b := fun h => hd.1 (congrArg supportPoint h)
  have hac : a≠c := fun h => hd.2.1 (congrArg supportPoint h)
  have hbc : b≠c := fun h => hd.2.2 (congrArg supportPoint h)
  have hnc : [a,b,c].Nodup := by simp [hab,hac,hbc]
  have hnzs : zs.Nodup := hnd.filter _
  have hle := hnzs.length_le_of_subset hsub
  have hge := hnc.length_le_of_subset hback
  have hlen : zs.length=3 := by simp only [List.length_cons,List.length_nil] at hle hge; omega
  simpa [exactlyThreeZeros,signs,List.filter_map,Function.comp_def,zs,a] using hlen

end ConvexUnfolding.SimplicialFaces
