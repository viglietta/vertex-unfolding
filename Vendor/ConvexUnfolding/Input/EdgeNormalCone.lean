module

public import ConvexUnfolding.Input.HullDimensionConverse

/-!
# Finite edge-normal cones have exactly two boundary directions

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
-/

@[expose] public section
namespace ConvexUnfolding.EdgeNormalCone

open Lean.Grind Std RationalArea SupportingFaces FiniteHullGenerators
  RationalTriangleTransfer BinaryTarget ExtremeHull HullVertices HullDimension
  TriangleEdges ExposedSegments ExposedEdgeSoundness ExposedEdgeCompleteness
  HullEdgeIncidence MeshHullGeometry HullDimensionConverse
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Vectors orthogonal to a nonzero cross product lie in the span of its two
independent factors, by direct coordinate elimination. -/
theorem span_of_dot_cross_zero (n m p : Point3 K)
    (hcross : fieldCross n m≠fieldZero) (horth : dot p (fieldCross n m)=0) :
    ∃s t : K, p=fieldAdd (fieldScale s n) (fieldScale t m) := by
  by_cases hz : (fieldCross n m).z=0
  · by_cases hy : (fieldCross n m).y=0
    · have hx : (fieldCross n m).x≠0 := by
        intro hx
        exact hcross (point_ext _ _ hx hy hz)
      refine ⟨(p.y*m.z-p.z*m.y)/(n.y*m.z-n.z*m.y),
        (n.y*p.z-n.z*p.y)/(n.y*m.z-n.z*m.y),?_⟩
      apply point_ext <;> unfold fieldAdd fieldScale fieldCross dot at * <;> grind
    · refine ⟨(p.z*m.x-p.x*m.z)/(n.z*m.x-n.x*m.z),
        (n.z*p.x-n.x*p.z)/(n.z*m.x-n.x*m.z),?_⟩
      apply point_ext <;> unfold fieldAdd fieldScale fieldCross dot at * <;> grind
  · refine ⟨(p.x*m.y-p.y*m.x)/(n.x*m.y-n.y*m.x),
      (n.x*p.y-n.y*p.x)/(n.x*m.y-n.y*m.x),?_⟩
    apply point_ext <;> unfold fieldAdd fieldScale fieldCross dot at * <;> grind

/-- Two independent normals orthogonal to a nonzero edge span every normal
through that edge. -/
theorem edge_normal_span (u n m p : Point3 K) (hu : u≠fieldZero)
    (hc : fieldCross n m≠fieldZero) (hn : dot n u=0) (hm : dot m u=0)
    (hp : dot p u=0) : ∃s t : K, p=fieldAdd (fieldScale s n) (fieldScale t m) := by
  have hun : dot u n=0 := by unfold dot at *; grind
  have hum : dot u m=0 := by unfold dot at *; grind
  obtain ⟨k,hk,hku⟩ := nonzero_normal_is_cross_multiple n m u hun hum hc hu
  have hh : dot p u=k*dot p (fieldCross n m) := by
    rw [hku]
    unfold fieldScale dot
    grind
  have hz : dot p (fieldCross n m)=0 := by
    have hz' : k*dot p (fieldCross n m)=0 := by rw [hp] at hh; grind
    rcases Field.of_mul_eq_zero hz' with h | h
    · exact False.elim (hk h)
    · exact h
  exact span_of_dot_cross_zero n m p hc hz

/-- Pure scalar boundary argument for a two-dimensional finite normal cone.
A supporting normal with a strict old row newly tight must be one of the two
first-contact boundary directions. -/
theorem coefficients_on_boundary (sp tp sm tm sx tx τp τm A B : K)
    (hp : 0<τp) (hm : 0<τm) (htp : 0<tp) (htm : tm<0)
    (hep : sp+τp*tp=0) (hem : sm-τm*tm=0)
    (hAp : A*sp+B*tp≤0) (hAm : A*sm+B*tm≤0)
    (hsx : sx<0) (hxp : sx+τp*tx≤0) (hxm : sx-τm*tx≤0)
    (hAx : A*sx+B*tx=0) (hn : A≠0 ∨ B≠0) :
    0<A ∧ (B=A*τp ∨ B= -A*τm) := by
  have hupper : B≤A*τp := by
    by_cases h : B≤A*τp
    · exact h
    · have hh : 0<B-A*τp := by grind
      have hprod := OrderedRing.mul_pos hh htp
      have hid : (B-A*τp)*tp=A*sp+B*tp := by grind
      rw [hid] at hprod
      grind
  have hlower : -A*τm≤B := by
    by_cases h : -A*τm≤B
    · exact h
    · have hh : 0< -A*τm-B := by grind
      have hprod := OrderedRing.mul_pos hh (show 0< -tm from by grind)
      have hid : (-A*τm-B)*(-tm)=A*sm+B*tm := by grind
      rw [hid] at hprod
      grind
  have hAnonneg : 0≤A := by
    by_cases h : 0≤A
    · exact h
    · have hh : 0< -A := by grind
      have hsum : 0<τp+τm := by grind
      have hprod := OrderedRing.mul_pos hh hsum
      have hid : (-A)*(τp+τm)= -(A*τp+A*τm) := by grind
      rw [hid] at hprod
      grind
  have hA : 0<A := by
    by_cases hzero : A=0
    · have hB : B=0 := by
        rw [hzero] at hupper hlower
        grind
      rcases hn with hn | hn
      · exact False.elim (hn hzero)
      · exact False.elim (hn hB)
    · grind
  refine ⟨hA,?_⟩
  rcases LinearOrder.trichotomy tx 0 with hneg | hzero | hpos
  · right
    by_cases he : B= -A*τm
    · exact he
    · have hgap : 0<B+A*τm := by grind
      have hprod := OrderedRing.mul_pos hgap (show 0< -tx from by grind)
      have hprod' := OrderedRing.mul_nonneg (Preorder.le_of_lt hA)
        (show 0≤ -(sx-τm*tx) from by grind)
      have hid : A*(-(sx-τm*tx))= -((B+A*τm)*(-tx)) := by grind
      rw [hid] at hprod'
      grind
  · have hf : False := by
      have hprod := OrderedRing.mul_pos hA (show 0< -sx from by grind)
      rw [hzero] at hAx
      have hid : A*(-sx)=0 := by grind
      rw [hid] at hprod
      grind
    exact hf.elim
  · left
    by_cases he : B=A*τp
    · exact he
    · have hgap : 0<A*τp-B := by grind
      have hprod := OrderedRing.mul_pos hgap hpos
      have hprod' := OrderedRing.mul_nonneg (Preorder.le_of_lt hA)
        (show 0≤ -(sx+τp*tx) from by grind)
      have hid : A*(-(sx+τp*tx))= -((A*τp-B)*tx) := by grind
      rw [hid] at hprod'
      grind

end ConvexUnfolding.EdgeNormalCone
