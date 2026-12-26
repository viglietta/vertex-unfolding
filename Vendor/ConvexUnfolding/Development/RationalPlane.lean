module

public import Init

/-!
# Rational root flattening and hinge placement

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The vectors in this module have actual rational coordinates. The root map is
a rational orthogonal reflection at the original metric scale. Its construction
uses a rational unit normal, which is supplied by a rational doubled area.
These are arithmetic lemmas, not a definition or proof of complexity-class
membership for the geometric decision language.
-/

@[expose] public section

namespace ConvexUnfolding.RationalArea

/-- A three-dimensional vector over the actual rational numbers. -/
structure Q3 where
  x : Rat
  y : Rat
  z : Rat
  deriving DecidableEq, Repr

/-- A two-dimensional vector over the actual rational numbers. -/
structure Q2 where
  x : Rat
  y : Rat
  deriving DecidableEq, Repr

/-- The Euclidean scalar product on rational three-dimensional vectors. -/
def dot3 (u v : Q3) : Rat := u.x*v.x + u.y*v.y + u.z*v.z

/-- The squared Euclidean norm in three dimensions. -/
def sq3 (v : Q3) : Rat := dot3 v v

/-- Coordinatewise vector subtraction in three dimensions. -/
def sub3 (u v : Q3) : Q3 := ⟨u.x-v.x, u.y-v.y, u.z-v.z⟩

/-- Scalar multiplication in three dimensions. -/
def scale3 (a : Rat) (v : Q3) : Q3 := ⟨a*v.x, a*v.y, a*v.z⟩

/-- The usual oriented cross product, using only rational arithmetic. -/
def cross3 (u v : Q3) : Q3 :=
  ⟨u.y*v.z-u.z*v.y, u.z*v.x-u.x*v.z, u.x*v.y-u.y*v.x⟩

/-- The third coordinate unit vector. -/
def axis3 : Q3 := ⟨0, 0, 1⟩

/-- A rational square is nonnegative. -/
theorem rational_square_nonneg (a : Rat) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have h' : a ≤ 0 := by grind
    exact Lean.Grind.OrderedRing.mul_nonneg_of_nonpos_of_nonpos h' h'

/-- Symmetry of the rational Euclidean scalar product. -/
theorem dot3_symm (u v : Q3) : dot3 u v = dot3 v u := by
  unfold dot3
  grind

/-- Expansion of two affine vector differences. -/
theorem dot3_sub_scaled (u v w : Q3) (a b : Rat) :
    dot3 (sub3 u (scale3 a w)) (sub3 v (scale3 b w)) =
      dot3 u v - b * dot3 u w - a * dot3 w v + a*b*sq3 w := by
  unfold sq3 dot3 sub3 scale3
  grind

/-- The rational reflection with normal vector `w`. -/
def reflect3 (w v : Q3) : Q3 :=
  sub3 v (scale3 (2 * dot3 w v / sq3 w) w)

/-- A reflection with nonzero squared normal length preserves scalar products. -/
theorem reflect3_dot (w u v : Q3) (hw : sq3 w ≠ 0) :
    dot3 (reflect3 w u) (reflect3 w v) = dot3 u v := by
  unfold reflect3
  rw [dot3_sub_scaled]
  have hsymm := dot3_symm u w
  grind

/-- A unit normal whose last coordinate is one equals the last coordinate axis. -/
theorem unit_last_one (n : Q3) (hn : sq3 n = 1) (hz : n.z = 1) :
    n.x = 0 ∧ n.y = 0 := by
  have hx := rational_square_nonneg n.x
  have hy := rational_square_nonneg n.y
  have hsum : n.x*n.x + n.y*n.y = 0 := by
    unfold sq3 dot3 at hn
    grind
  have hx0 : n.x*n.x = 0 := by grind
  have hy0 : n.y*n.y = 0 := by grind
  grind

/-- The Householder normal has nonzero norm unless the input normal is already
the last coordinate axis. -/
theorem householder_denominator (n : Q3) (hn : sq3 n = 1) (hz : n.z ≠ 1) :
    sq3 (sub3 n axis3) ≠ 0 := by
  unfold sq3 dot3 sub3 axis3 at *
  grind

/-- A rational orthogonal map that takes a unit normal to the last axis. -/
def flatten3 (n v : Q3) : Q3 :=
  if n.z = 1 then v else reflect3 (sub3 n axis3) v

/-- The flattening map preserves the physical Euclidean scalar product. -/
theorem flatten3_dot (n u v : Q3) (hn : sq3 n = 1) :
    dot3 (flatten3 n u) (flatten3 n v) = dot3 u v := by
  unfold flatten3
  split
  · rfl
  · exact reflect3_dot _ _ _ (householder_denominator n hn ‹n.z ≠ 1›)

/-- Vectors tangent to the input normal acquire exactly zero last coordinate. -/
theorem flatten3_tangent (n v : Q3) (hn : sq3 n = 1) (hv : dot3 n v = 0) :
    (flatten3 n v).z = 0 := by
  unfold flatten3
  split
  · obtain ⟨hx, hy⟩ := unit_last_one n hn ‹n.z = 1›
    unfold dot3 at hv
    grind
  · have hw := householder_denominator n hn ‹n.z ≠ 1›
    unfold reflect3 sub3 scale3 axis3 sq3 dot3 at *
    grind

/-- Discard the last (zero, on tangent vectors) coordinate after flattening. -/
def plane2 (n v : Q3) : Q2 := ⟨(flatten3 n v).x, (flatten3 n v).y⟩

/-- The two-dimensional rational Euclidean scalar product. -/
def dot2 (u v : Q2) : Rat := u.x*v.x + u.y*v.y

/-- The squared Euclidean norm in two dimensions. -/
def sq2 (v : Q2) : Rat := dot2 v v

/-- Coordinatewise vector subtraction in two dimensions. -/
def sub2 (u v : Q2) : Q2 := ⟨u.x-v.x, u.y-v.y⟩

/-- The oriented planar determinant. -/
def det2 (u v : Q2) : Rat := u.x*v.y-u.y*v.x

/-- On the root-face plane the rational two-dimensional coordinates preserve
all scalar products, with no scaling. -/
theorem plane2_dot (n u v : Q3) (hn : sq3 n = 1)
    (hu : dot3 n u = 0) (hv : dot3 n v = 0) :
    dot2 (plane2 n u) (plane2 n v) = dot3 u v := by
  have h := flatten3_dot n u v hn
  have hu0 := flatten3_tangent n u hn hu
  have hv0 := flatten3_tangent n v hn hv
  unfold plane2 dot2 dot3 at *
  grind

/-- Lagrange's identity, in rational three-dimensional coordinates. -/
theorem cross3_sq (u v : Q3) :
    sq3 (cross3 u v) = sq3 u * sq3 v - dot3 u v * dot3 u v := by
  unfold cross3 sq3 dot3
  grind

/-- The cross product is perpendicular to its first argument. -/
theorem cross3_dot_left (u v : Q3) : dot3 (cross3 u v) u = 0 := by
  unfold cross3 dot3
  grind

/-- The cross product is perpendicular to its second argument. -/
theorem cross3_dot_right (u v : Q3) : dot3 (cross3 u v) v = 0 := by
  unfold cross3 dot3
  grind

/-- Divide the oriented area vector by a nonzero rational doubled area. -/
def rationalNormal (u v : Q3) (δ : Rat) : Q3 := scale3 (1/δ) (cross3 u v)

/-- A rational doubled area gives a rational unit normal. -/
theorem rationalNormal_unit (u v : Q3) (δ : Rat) (hδ : δ ≠ 0)
    (harea : δ*δ = sq3 (cross3 u v)) : sq3 (rationalNormal u v δ) = 1 := by
  unfold rationalNormal scale3 sq3 dot3 at *
  grind

/-- The rational unit normal is perpendicular to the first root edge. -/
theorem rationalNormal_left (u v : Q3) (δ : Rat) :
    dot3 (rationalNormal u v δ) u = 0 := by
  have h := cross3_dot_left u v
  unfold rationalNormal scale3 dot3 at *
  grind

/-- The rational unit normal is perpendicular to the second root edge. -/
theorem rationalNormal_right (u v : Q3) (δ : Rat) :
    dot3 (rationalNormal u v δ) v = 0 := by
  have h := cross3_dot_right u v
  unfold rationalNormal scale3 dot3 at *
  grind

/-- The squared norm of a difference is expressed by its Gram matrix. -/
theorem sq2_sub (u v : Q2) :
    sq2 (sub2 u v) = sq2 u + sq2 v - 2 * dot2 u v := by
  unfold sq2 sub2 dot2
  grind

/-- The corresponding rational three-dimensional difference identity. -/
theorem sq3_sub (u v : Q3) :
    sq3 (sub3 u v) = sq3 u + sq3 v - 2 * dot3 u v := by
  unfold sq3 sub3 dot3
  grind

/-- All three squared side lengths of a rational-area root triangle are
preserved by the constructed rational placement at physical scale. -/
theorem rationalRoot_metrics (u v : Q3) (δ : Rat) (hδ : δ ≠ 0)
    (harea : δ*δ = sq3 (cross3 u v)) :
    let n := rationalNormal u v δ
    sq2 (plane2 n u) = sq3 u ∧ sq2 (plane2 n v) = sq3 v ∧
      sq2 (sub2 (plane2 n u) (plane2 n v)) = sq3 (sub3 u v) := by
  dsimp only
  have hn := rationalNormal_unit u v δ hδ harea
  have hu := rationalNormal_left u v δ
  have hv := rationalNormal_right u v δ
  have hu' := plane2_dot _ u u hn hu hu
  have hv' := plane2_dot _ v v hn hv hv
  have huv := plane2_dot _ u v hn hu hv
  change sq2 _ = _ at hu' hv'
  refine ⟨hu', hv', ?_⟩
  rw [sq2_sub, sq3_sub, hu', hv', huv]
  rfl

/-- The vector to a third corner using parallel and perpendicular hinge
coefficients. The hinge starts at the origin and has endpoint `u`. -/
def hingeVector (u : Q2) (a b : Rat) : Q2 :=
  ⟨a*u.x-b*u.y, a*u.y+b*u.x⟩

/-- Parallel and perpendicular coefficients give the expected dot product. -/
theorem hingeVector_dot (u : Q2) (a b : Rat) :
    dot2 u (hingeVector u a b) = a * sq2 u := by
  unfold sq2 dot2 hingeVector
  grind

/-- The hinge vector has squared length `(a²+b²)` times the hinge squared length. -/
theorem hingeVector_sq (u : Q2) (a b : Rat) :
    sq2 (hingeVector u a b) = (a*a+b*b) * sq2 u := by
  unfold sq2 dot2 hingeVector
  grind

/-- The determinant of the hinge and new side is its perpendicular coefficient
times the hinge squared length. -/
theorem hingeVector_det (u : Q2) (a b : Rat) :
    det2 u (hingeVector u a b) = b * sq2 u := by
  unfold det2 hingeVector sq2 dot2
  grind

/-- Rational hinge transport preserves the three triangle metrics and the
signed doubled area. Both sides of the hinge are obtained by choosing the sign
of `δ`; its square is the Gram determinant. -/
theorem rationalHinge_metrics (u : Q2) (p t δ : Rat) (hu : sq2 u ≠ 0)
    (harea : δ*δ = sq2 u * t - p*p) :
    let v := hingeVector u (p / sq2 u) (δ / sq2 u)
    dot2 u v = p ∧ sq2 v = t ∧
      sq2 (sub2 u v) = sq2 u + t - 2*p ∧ det2 u v = δ := by
  dsimp only
  have hp := hingeVector_dot u (p / sq2 u) (δ / sq2 u)
  have ht := hingeVector_sq u (p / sq2 u) (δ / sq2 u)
  have hd := hingeVector_det u (p / sq2 u) (δ / sq2 u)
  have hp' : dot2 u (hingeVector u (p / sq2 u) (δ / sq2 u)) = p := by grind
  have ht' : sq2 (hingeVector u (p / sq2 u) (δ / sq2 u)) = t := by grind
  refine ⟨hp', ht', ?_, ?_⟩
  · rw [sq2_sub, hp', ht']
  · grind

end ConvexUnfolding.RationalArea
