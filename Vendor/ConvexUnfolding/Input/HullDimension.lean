module

public import ConvexUnfolding.Input.HullVertices

/-!
# Actual full-dimensionality and exclusion of containing planes

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
-/

@[expose] public section
namespace ConvexUnfolding.HullDimension

open Lean.Grind Std RationalArea SupportingFaces FiniteHullGenerators
  RationalTriangleTransfer BinaryTarget HullVertices

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Four affinely independent points, via their nonzero ordinary determinant. -/
def IndependentFour (a b c d : Point3 K) : Prop :=
  dot (fieldCross (fieldSub b a) (fieldSub c a)) (fieldSub d a)≠0

/-- Full affine dimension three, independently of any hull algorithm. -/
def FullDimensional (S : Point3 K → Prop) : Prop :=
  ∃a b c d, S a ∧ S b ∧ S c ∧ S d ∧ IndependentFour a b c d

theorem fullDimensional_hull (S : Point3 K → Prop) (h : FullDimensional S) :
    FullDimensional (Hull S) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hi⟩ := h
  exact ⟨a,b,c,d,Hull.point ha,Hull.point hb,Hull.point hc,Hull.point hd,hi⟩

/-- A functional constant on four affinely independent points is zero. -/
theorem constant_functional_zero (a b c d n : Point3 K) (t : K)
    (hi : IndependentFour a b c d)
    (ha : dot n a=t) (hb : dot n b=t) (hc : dot n c=t) (hd : dot n d=t) :
    n=fieldZero := by
  have hu : dot n (fieldSub b a)=0 := by rw [dot_fieldSub,ha,hb]; grind
  have hv : dot n (fieldSub c a)=0 := by rw [dot_fieldSub,ha,hc]; grind
  have hw : dot n (fieldSub d a)=0 := by rw [dot_fieldSub,ha,hd]; grind
  have hcross : fieldCross (fieldSub b a) (fieldSub c a)≠fieldZero := by
    intro hz
    apply hi
    change dot (fieldCross (fieldSub b a) (fieldSub c a)) (fieldSub d a)=0
    rw [hz]
    unfold dot fieldZero
    grind
  obtain ⟨s,hs⟩ := normal_is_cross_multiple (fieldSub b a) (fieldSub c a) n hu hv hcross
  rw [hs,dot_fieldScale] at hw
  have hs0 : s=0 := by
    rcases Field.of_mul_eq_zero hw with h | h
    · exact h
    · exact False.elim (hi h)
  rw [hs,hs0]
  apply point_ext <;> unfold fieldScale fieldZero <;> grind

/-- No nonzero affine plane contains a full-dimensional set. -/
theorem fullDimensional_not_in_plane (S : Point3 K → Prop) (h : FullDimensional S)
    (n a : Point3 K) (hn : n≠fieldZero) :
    ∃v, S v ∧ dot n (fieldSub v a)≠0 := by
  classical
  apply Classical.byContradiction
  intro hnone
  have hall : ∀v, S v → dot n v=dot n a := by
    intro v hv
    have hz : dot n (fieldSub v a)=0 := by
      apply Classical.byContradiction
      intro hne
      exact hnone ⟨v,hv,hne⟩
    rw [dot_fieldSub] at hz
    grind
  obtain ⟨p,q,r,s,hp,hq,hr,hs,hi⟩ := h
  exact hn (constant_functional_zero p q r s n (dot n a) hi
    (hall p hp) (hall q hq) (hall r hr) (hall s hs))

/-- The actual finite full-dimension test yields four original generators,
with the same nonzero determinant in every ordered extension. -/
theorem fullDimension_gives_independent (vs : List Q3) (hlen : 2≤vs.length)
    (hcheck : fullDimension vs=true) : FullDimensional (VertexSet (K:=K) vs) := by
  unfold fullDimension at hcheck
  dsimp only at hcheck
  split at hcheck
  next => simp at hcheck
  next v hfind =>
    have hv : v∈vs := List.mem_of_mem_drop (List.mem_of_find?_eq_some hfind)
    obtain ⟨p,hp,hdet⟩ := List.any_eq_true.mp hcheck
    have hdet' : dot3 (cross3 (sub3 (pointAt vs 1) (pointAt vs 0))
        (sub3 v (pointAt vs 0))) (sub3 p (pointAt vs 0))≠0 := by simpa using hdet
    have h0 : pointAt vs 0∈vs := pointAt_mem vs 0 (by omega)
    have h1 : pointAt vs 1∈vs := pointAt_mem vs 1 (by omega)
    have member (q : Q3) (hq : q∈vs) : VertexSet (K:=K) vs (liftQ q) :=
      ⟨supportPoint q,List.mem_map.mpr ⟨q,hq,rfl⟩,rfl⟩
    refine ⟨liftQ (pointAt vs 0),liftQ (pointAt vs 1),liftQ v,liftQ p,
      member _ h0,member _ h1,member _ hv,member _ hp,?_⟩
    unfold IndependentFour
    rw [fieldSub_liftQ,fieldSub_liftQ,fieldSub_liftQ,fieldCross_liftQ,dot_liftQ]
    intro hz
    exact hdet' ((embed_eq_zero _).mp hz)

/-- Successful hull validation proves actual affine dimension three of its
original generator set, without assuming any dimension certificate. -/
theorem hullFacets_fullDimensional (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) : FullDimensional (VertexSet (K:=K) vs) := by
  have h := hullFacets_input_checks vs fs hscan
  exact fullDimension_gives_independent vs (by omega) h.2

/-- In particular the independent convex body has affine dimension three. -/
theorem hullFacets_body_fullDimensional (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) : FullDimensional (Body (K:=K) vs) :=
  fullDimensional_hull _ (hullFacets_fullDimensional vs fs hscan)

end ConvexUnfolding.HullDimension
