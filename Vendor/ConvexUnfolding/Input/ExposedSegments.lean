module

public import ConvexUnfolding.Input.FinitePlanePerturb

/-!
# Independent exposed segment faces and elementary three-dimensional algebra

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
-/

@[expose] public section
namespace ConvexUnfolding.ExposedSegments

open Lean.Grind Std RationalArea SupportingFaces FiniteHullGenerators
  RationalTriangleTransfer BinaryTarget ExtremeHull HullVertices HullDimension
  TriangleEdges FinitePlanePerturb
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- An ordinary nondegenerate exposed segment of a convex hull. The definition
uses a supporting linear functional and equality of point sets, with no labels,
scan result, or assumed correctness certificate. -/
def ExposedSegment (S : Point3 K → Prop) (a b : Point3 K) : Prop :=
  a≠b ∧ ∃n : Point3 K, ∃d : K, n≠fieldZero ∧
    (∀v, S v → dot n v≤d) ∧
    ∀p, Exposed S n d p ↔ InSegment a b p

/-- The hull of two points is their ordinary closed line segment. -/
theorem segment_hull_iff (a b p : Point3 K) :
    Hull (fun q => q=a ∨ q=b) p ↔ InSegment a b p := by
  constructor
  · exact hull_minimal _ _ (by
      intro q hq
      rcases hq with hq | hq
      · rw [hq]
        exact inSegment_left a b
      · rw [hq]
        exact inSegment_right a b) (segment_convex a b) p
  · rintro ⟨u,v,hu,hv,hs,rfl⟩
    exact Hull.combine hu hv hs (Hull.point (Or.inl rfl)) (Hull.point (Or.inr rfl))

/-- An extreme point lying in a segment of the body is one of its endpoints. -/
theorem extreme_in_segment_endpoints (C : Point3 K → Prop) (a b p : Point3 K)
    (ha : C a) (hb : C b) (hp : Extreme C p) (hs : InSegment a b p) : p=a ∨ p=b := by
  obtain ⟨u,v,hu,hv,hs,he⟩ := hs
  by_cases hu0 : u=0
  · have hv1 : v=1 := by grind
    right
    simpa only [hu0,hv1,mix_zero_left] using he
  · by_cases hv0 : v=0
    · have hu1 : u=1 := by grind
      left
      simpa only [hu1,hv0,mix_zero_right] using he
    · have hh := hp.2 a b u v ha hb (by grind) (by grind) hs he
      exact Or.inl hh.1.symm

/-- A nontrivial segment has unique affine coordinates at its first endpoint. -/
theorem mix_at_first_coefficient (a b : Point3 K) (u v : K) (hab : a≠b)
    (hs : u+v=1) (he : mix u v a b=a) : v=0 := by
  by_cases hv : v=0
  · exact hv
  · have hx := congrArg Point3.x he
    have hy := congrArg Point3.y he
    have hz := congrArg Point3.z he
    have heq : a=b := by
      apply point_ext <;> unfold mix at * <;> grind
    exact False.elim (hab heq)

/-- Segment endpoints are extreme points of the segment, directly from the
ordinary positive-combination definition. -/
theorem segment_first_extreme (a b : Point3 K) (hab : a≠b) :
    Extreme (InSegment a b) a := by
  refine ⟨inSegment_left a b,?_⟩
  intro x y u v hx hy hu hv huv he
  obtain ⟨α,β,hα,hβ,hs,hx⟩ := hx
  obtain ⟨α',β',hα',hβ',hs',hy⟩ := hy
  have hc : mix (u*α+v*α') (u*β+v*β') a b=a := by
    calc
      mix (u*α+v*α') (u*β+v*β') a b = mix u v (mix α β a b) (mix α' β' a b) := by
        apply point_ext <;> unfold mix <;> grind
      _ = a := by rw [←hx,←hy]; exact he.symm
  have hb0 := mix_at_first_coefficient a b _ _ hab (by grind) hc
  have h1 := OrderedRing.mul_nonneg (Preorder.le_of_lt hu) hβ
  have h2 := OrderedRing.mul_nonneg (Preorder.le_of_lt hv) hβ'
  have huβ : u*β=0 := by grind
  have hvβ : v*β'=0 := by grind
  have hβ0 : β=0 := by
    rcases Field.of_mul_eq_zero huβ with h | h
    · have hf : False := by grind
      exact hf.elim
    · exact h
  have hβ0' : β'=0 := by
    rcases Field.of_mul_eq_zero hvβ with h | h
    · have hf : False := by grind
      exact hf.elim
    · exact h
  have hα1 : α=1 := by grind
  have hα1' : α'=1 := by grind
  exact ⟨by simpa only [hα1,hβ0,mix_zero_right] using hx,
    by simpa only [hα1',hβ0',mix_zero_right] using hy⟩

theorem exposedSegment_endpoints_extreme (S : Point3 K → Prop) (a b : Point3 K)
    (h : ExposedSegment S a b) : Extreme (Hull S) a ∧ Extreme (Hull S) b := by
  obtain ⟨hab,n,d,hn,hs,he⟩ := h
  have hface := isFace_congr _ _ _ he (exposed_isFace S n d hs)
  refine ⟨extreme_of_face _ _ hface a (segment_first_extreme a b hab),?_⟩
  apply extreme_of_face _ _ hface b
  exact (extreme_congr _ _ (fun p => (inSegment_symm a b p).symm) b).mp
    (segment_first_extreme b a (Ne.symm hab))

/-- Every exposed segment satisfies the ordinary convex-face segment property. -/
theorem exposedSegment_segmentFace (S : Point3 K → Prop) (a b : Point3 K)
    (h : ExposedSegment S a b) : SegmentFace (Hull S) a b := by
  obtain ⟨hab,n,d,hn,hs,he⟩ := h
  exact ⟨hab,isFace_congr _ _ _ he (exposed_isFace S n d hs)⟩

/-- Strict equality rows characterize an exposed segment exactly. -/
theorem exposedSegment_of_zero_set (S : Point3 K → Prop) (a b n : Point3 K) (d : K)
    (hab : a≠b) (ha : S a) (hb : S b) (hn : n≠fieldZero)
    (hs : ∀v, S v → dot n v≤d)
    (hz : ∀v, S v → (dot n v=d ↔ v=a ∨ v=b)) : ExposedSegment S a b := by
  refine ⟨hab,n,d,hn,hs,?_⟩
  intro p
  constructor
  · rintro ⟨hp,hpd⟩
    apply (segment_hull_iff a b p).mp
    have hh := hull_on_support S n d hs p hp hpd
    exact hull_mono _ _ (fun q hq => (hz q hq.1).mp hq.2) p hh
  · intro hp
    obtain ⟨u,v,hu,hv,huv,he⟩ := hp
    refine ⟨?_,?_⟩
    · rw [he]
      exact Hull.combine hu hv huv (Hull.point ha) (Hull.point hb)
    · rw [he,dot_mix,(hz a ha).mpr (Or.inl rfl),(hz b hb).mpr (Or.inr rfl)]
      grind

/-- A nonzero vector whose cross product with another vector vanishes spans
that other vector. This is a direct coordinate proof over any field. -/
theorem cross_zero_multiple (u v : Point3 K) (hu : u≠fieldZero)
    (hcross : fieldCross u v=fieldZero) : ∃t : K, v=fieldScale t u := by
  have hxy := congrArg Point3.z hcross
  have hxz := congrArg Point3.y hcross
  have hyz := congrArg Point3.x hcross
  simp only [fieldCross,fieldZero] at hxy hxz hyz
  by_cases hx : u.x=0
  · by_cases hy : u.y=0
    · have hz : u.z≠0 := by
        intro hz
        exact hu (point_ext _ _ hx hy hz)
      refine ⟨v.z/u.z,?_⟩
      apply point_ext <;> unfold fieldScale <;> grind
    · refine ⟨v.y/u.y,?_⟩
      apply point_ext <;> unfold fieldScale <;> grind
  · refine ⟨v.x/u.x,?_⟩
    apply point_ext <;> unfold fieldScale <;> grind

/-- A functional constant at two distinct points is constant on their line. -/
theorem collinear_functional (a b c n : Point3 K) (hab : a≠b)
    (hc : Collinear a b c) (he : dot n b=dot n a) : dot n c=dot n a := by
  have hu : fieldSub b a≠fieldZero := by
    intro hz
    have hx := congrArg Point3.x hz
    have hy := congrArg Point3.y hz
    have hz' := congrArg Point3.z hz
    apply hab
    apply point_ext <;> unfold fieldSub fieldZero at * <;> grind
  obtain ⟨t,ht⟩ := cross_zero_multiple (fieldSub b a) (fieldSub c a) hu
    ((collinear_iff_fieldCross_zero a b c).mp hc)
  have hh : dot n (fieldSub c a)=t*dot n (fieldSub b a) := by
    rw [ht]
    unfold dot fieldScale
    grind
  rw [dot_fieldSub,dot_fieldSub,he] at hh
  grind

/-- Two independent directions admit a linear functional with any two
prescribed values. This is a 2-by-2 coordinate solve, with no separation oracle. -/
theorem functional_two_values (u v : Point3 K) (huv : fieldCross u v≠fieldZero)
    (s t : K) : ∃n : Point3 K, dot n u=s ∧ dot n v=t := by
  by_cases hz : (fieldCross u v).z=0
  · by_cases hy : (fieldCross u v).y=0
    · have hx : (fieldCross u v).x≠0 := by
        intro hx
        exact huv (point_ext _ _ hx hy hz)
      refine ⟨⟨0,(s*v.z-t*u.z)/(u.y*v.z-u.z*v.y),
        (t*u.y-s*v.y)/(u.y*v.z-u.z*v.y)⟩,?_,?_⟩ <;>
        unfold dot fieldCross at * <;> grind
    · refine ⟨⟨(t*u.z-s*v.z)/(u.z*v.x-u.x*v.z),0,
        (s*v.x-t*u.x)/(u.z*v.x-u.x*v.z)⟩,?_,?_⟩ <;>
        unfold dot fieldCross at * <;> grind
  · refine ⟨⟨(s*v.y-t*u.y)/(u.x*v.y-u.y*v.x),
      (t*u.x-s*v.x)/(u.x*v.y-u.y*v.x),0⟩,?_,?_⟩ <;>
      unfold dot fieldCross at * <;> grind

/-- Addition of field vectors, used only to state the actual perturbed normal. -/
def fieldAdd (p q : Point3 K) : Point3 K := ⟨p.x+q.x,p.y+q.y,p.z+q.z⟩

theorem dot_fieldAdd (n m p : Point3 K) : dot (fieldAdd n m) p=dot n p+dot m p := by
  unfold fieldAdd dot
  grind

theorem cross_dot_left (u v : Point3 K) : dot (fieldCross u v) u=0 := by
  unfold fieldCross dot
  grind

theorem cross_dot_right (u v : Point3 K) : dot (fieldCross u v) v=0 := by
  unfold fieldCross dot
  grind

end ConvexUnfolding.ExposedSegments
