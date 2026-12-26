module

public import ConvexUnfolding.Development.RationalTriangleTransfer

/-!
# Ordered-field planar rigidity and rational hinge completeness

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

All maps are explicit affine coordinate formulas over genuine ordered fields.
The rational interpretation is the canonical numerator/denominator embedding.
-/

@[expose] public section

namespace ConvexUnfolding.PlaneRigidity

open Lean.Grind Std TriangleSemantics RationalTriangleTransfer

attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type u} [Field K]

/-- The zero planar vector. -/
def zero : Point K := (0,0)

/-- Planar vector addition. -/
def add (u v : Point K) : Point K := (u.1+v.1, u.2+v.2)

/-- Planar vector subtraction. -/
def sub (u v : Point K) : Point K := (u.1-v.1, u.2-v.2)

/-- The ordinary planar dot product. -/
def dot (u v : Point K) : K := u.1*v.1+u.2*v.2

/-- Squared Euclidean vector length. -/
def sq (u : Point K) : K := dot u u

/-- The planar oriented determinant. -/
def det (u v : Point K) : K := u.1*v.2-u.2*v.1

/-- The vector `a*u+b*J(u)`, where `J` is rotation by a quarter turn. -/
def hinge (u : Point K) (a b : K) : Point K :=
  (a*u.1-b*u.2, a*u.2+b*u.1)

/-- Squared distance expressed by the Gram data. -/
theorem sq_sub (u v : Point K) : sq (sub u v) = sq u+sq v-2*dot u v := by
  unfold sq sub dot
  grind

/-- Lagrange's determinant/dot-product identity. -/
theorem lagrange (u v : Point K) : dot u v*dot u v + det u v*det u v = sq u*sq v := by
  unfold sq dot det
  grind

/-- Polarization of Lagrange's identity. -/
theorem lagrange_polarized (u v w : Point K) :
    dot u v*dot u w + det u v*det u w = sq u*dot v w := by
  unfold sq dot det
  grind

/-- Dot products between vectors expressed in the orthogonal hinge basis. -/
theorem hinge_dot (u : Point K) (a b c d : K) :
    dot (hinge u a b) (hinge u c d) = (a*c+b*d)*sq u := by
  unfold sq dot hinge
  grind

/-- Cramer's reconstruction in the orthogonal basis `u,J(u)`. -/
theorem hinge_reconstruction (u v : Point K) (hu : sq u ≠ 0) :
    v = hinge u (dot u v / sq u) (det u v / sq u) := by
  apply Prod.ext <;> unfold sq dot det hinge at * <;> grind

/-- Equality of squares in a field leaves exactly the two signs. -/
theorem square_two_signs (a b : K) (h : a*a=b*b) : a=b ∨ a= -b := by
  have hf : (a-b)*(a+b)=0 := by grind
  rcases Field.of_mul_eq_zero hf with hm | hp
  · left; grind
  · right; grind

/-- The metrics of a triangle determine its third corner up to the two hinge sides. -/
theorem hinge_two_choices (u v : Point K) (p t δ : K) (hu : sq u ≠ 0)
    (hp : dot u v=p) (ht : sq v=t) (harea : δ*δ=sq u*t-p*p) :
    v=hinge u (p/sq u) (δ/sq u) ∨ v=hinge u (p/sq u) (-δ/sq u) := by
  have hlag := lagrange u v
  have hd : det u v*det u v=δ*δ := by grind
  have hv := hinge_reconstruction u v hu
  rcases square_two_signs (det u v) δ hd with hpos | hneg
  · left; simpa only [hp, hpos] using hv
  · right; simpa only [hp, hneg] using hv

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Squares are nonnegative in an ordered field. -/
theorem square_nonnegative (x : K) : 0≤x*x := by
  by_cases h : 0≤x
  · exact OrderedRing.mul_nonneg h h
  · have hn : x≤0 := by grind
    exact OrderedRing.mul_nonneg_of_nonpos_of_nonpos hn hn

/-- A planar vector of zero squared length is the zero vector. -/
theorem sq_zero_iff (u : Point K) : sq u=0 ↔ u=zero := by
  constructor
  · intro h
    have hx := square_nonnegative u.1
    have hy := square_nonnegative u.2
    have hx0 : u.1*u.1=0 := by unfold sq dot at h; grind
    have hy0 : u.2*u.2=0 := by unfold sq dot at h; grind
    apply Prod.ext <;> unfold zero <;> grind
  · intro h
    simp [h, sq, dot, zero]
    grind

/-- A nonzero hinge has nonzero squared length. -/
theorem sq_nonzero (u : Point K) (hu : u≠zero) : sq u≠0 := by
  intro h
  exact hu ((sq_zero_iff u).mp h)

/-- Canonical rational interpretation commutes with addition. -/
theorem lift_add (u v : Point Rat) :
    liftPoint (K:=K) (add u v) = add (liftPoint u) (liftPoint v) := by
  simp [liftPoint, add, embed_add]

/-- Canonical rational interpretation commutes with subtraction. -/
theorem lift_sub (u v : Point Rat) :
    liftPoint (K:=K) (sub u v) = sub (liftPoint u) (liftPoint v) := by
  simp [liftPoint, sub, embed_sub]

/-- Canonical rational interpretation preserves dot products. -/
theorem lift_dot (u v : Point Rat) :
    dot (liftPoint (K:=K) u) (liftPoint v) = embed (dot u v) := by
  simp [liftPoint, dot, embed_add, embed_mul]

/-- Canonical rational interpretation preserves squared lengths. -/
theorem lift_sq (u : Point Rat) : sq (liftPoint (K:=K) u) = embed (sq u) := lift_dot u u

/-- Canonical rational interpretation commutes with the hinge formula. -/
theorem lift_hinge (u : Point Rat) (a b : Rat) :
    liftPoint (K:=K) (hinge u a b) = hinge (liftPoint u) (embed a) (embed b) := by
  simp [liftPoint, hinge, embed_add, embed_sub, embed_mul]

/-- The canonical rational embedding is injective. -/
theorem embed_injective (a b : Rat) (h : embed (K:=K) a=embed b) : a=b := by
  have hz : embed (K:=K) (a-b)=0 := by rw [embed_sub]; grind
  have := (embed_eq_zero (K:=K) (a-b)).mp hz
  grind

/-- Any field-valued third corner with the specified rational metrics equals
one of the two explicitly rational hinge placements. -/
theorem rational_hinge_complete (u : Point Rat) (v : Point K) (p t δ : Rat)
    (hu : u≠zero) (hp : dot (liftPoint u) v=embed p) (ht : sq v=embed t)
    (harea : δ*δ=sq u*t-p*p) :
    v=liftPoint (hinge u (p/sq u) (δ/sq u)) ∨
      v=liftPoint (hinge u (p/sq u) (-δ/sq u)) := by
  have hs : sq u≠0 := sq_nonzero u hu
  have hsK : sq (liftPoint (K:=K) u)≠0 := by
    rw [lift_sq]
    intro h
    exact hs ((embed_eq_zero (K:=K) (sq u)).mp h)
  have haK : embed (K:=K) δ*embed δ = sq (liftPoint u)*embed t-embed p*embed p := by
    rw [lift_sq, ← embed_mul, ← embed_mul, ← embed_mul, ← embed_sub, harea]
  have hh := hinge_two_choices (liftPoint u) v (embed p) (embed t) (embed δ) hsK hp ht haK
  simpa only [lift_hinge, lift_sq, embed, Field.NormNum.ofRat_div, Field.NormNum.ofRat_neg] using hh

end ConvexUnfolding.PlaneRigidity
