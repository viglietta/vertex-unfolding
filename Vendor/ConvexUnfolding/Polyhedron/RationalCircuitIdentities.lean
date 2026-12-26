module

public import ConvexUnfolding.Development.RationalPlane

/-!
# Arbitrary-relief algebra of the actual rational stellar circuit

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The scalar formulas below are those in
the reference program,
used with independently chosen birth reliefs elsewhere. The theorems are
exact rational identities, with every denominator hypothesis stated. No
uniform-relief scaling assumption is used. Domain estimates, the full stellar
history, strict support, and the real derivative interpretation remain separate.
-/

@[expose] public section

namespace ConvexUnfolding.SectionB.RationalCircuitIdentities

open Lean.Grind ConvexUnfolding.RationalArea

theorem q3_ext {a b : Q3} (hx : a.x=b.x) (hy : a.y=b.y) (hz : a.z=b.z) : a=b := by
  cases a
  cases b
  simp_all

/-- Coordinatewise rational vector addition. -/
def add3 (a b : Q3) : Q3 := ⟨a.x+b.x, a.y+b.y, a.z+b.z⟩

/-- Rational normal-circle parametrization around a tangent physical edge. -/
def normalCircle (edge normal : Q3) (t : Rat) : Q3 :=
  let z := sq3 edge * t * t
  scale3 (1 / (1+z))
    (add3 (scale3 (1-z) normal) (scale3 (2*t) (cross3 edge normal)))

theorem scale3_sq (a : Rat) (v : Q3) :
    sq3 (scale3 a v) = a*a*sq3 v := by
  unfold scale3 sq3 dot3
  grind

theorem add3_sq (a b : Q3) :
    sq3 (add3 a b) = sq3 a + 2*dot3 a b + sq3 b := by
  unfold add3 sq3 dot3
  grind

theorem scale3_dot (a b : Rat) (u v : Q3) :
    dot3 (scale3 a u) (scale3 b v) = a*b*dot3 u v := by
  unfold scale3 dot3
  grind

theorem add3_dot (u v w : Q3) :
    dot3 (add3 u v) w = dot3 u w + dot3 v w := by
  unfold add3 dot3
  grind

/-- The denominator of the normal-circle map cannot vanish over rationals. -/
theorem normalCircle_denominator (edge : Q3) (t : Rat) :
    1 + sq3 edge*t*t ≠ 0 := by
  have hx := rational_square_nonneg (edge.x*t)
  have hy := rational_square_nonneg (edge.y*t)
  have hz := rational_square_nonneg (edge.z*t)
  unfold sq3 dot3
  grind

/-- Unit length of the side normal, for any rational circle parameter. -/
theorem normalCircle_unit (edge normal : Q3) (t : Rat)
    (hn : sq3 normal = 1) (he : dot3 edge normal = 0) :
    sq3 (normalCircle edge normal t) = 1 := by
  have hden := normalCircle_denominator edge t
  have hcross := cross3_sq edge normal
  have horth := cross3_dot_right edge normal
  have horth' := dot3_symm normal (cross3 edge normal)
  unfold normalCircle
  rw [scale3_sq, add3_sq, scale3_sq, scale3_dot, scale3_sq]
  grind

/-- The side plane contains the entire inherited edge. -/
theorem normalCircle_tangent (edge normal : Q3) (t : Rat)
    (he : dot3 edge normal = 0) :
    dot3 (normalCircle edge normal t) edge = 0 := by
  have hcross := cross3_dot_left edge normal
  have hsymm := dot3_symm normal edge
  unfold normalCircle add3 scale3 dot3 at *
  grind

/-- Stored physical coordinates `(x,y,s*H)`. -/
def physicalPoint (s : Rat) (p : Q3) : Q3 := ⟨p.x,p.y,s*p.z⟩

/-- Stored normals `(a,b,c)` represent `(s*a,s*b,c)`. -/
def physicalNormal (s : Rat) (n : Q3) : Q3 := ⟨s*n.x,s*n.y,n.z⟩

/-- Literal side-normal formula returned by `stellar_step`, before plane solve. -/
def stellarSide (u : Rat) (edge normal : Q3) (R T : Rat) : Q3 :=
  let q := edge.x*edge.x + edge.y*edge.y + u*edge.z*edge.z
  let z := q*u*R*R*T*T
  let mx := edge.y*normal.z-u*edge.z*normal.y
  let my := u*edge.z*normal.x-edge.x*normal.z
  let mz := edge.x*normal.y-edge.y*normal.x
  ⟨((1-z)*normal.x+2*R*T*mx)/(1+z),
    ((1-z)*normal.y+2*R*T*my)/(1+z),
    ((1-z)*normal.z+2*u*R*T*mz)/(1+z)⟩

/-- The actual scaled-coordinate formula is exactly the physical circle map. -/
theorem stellarSide_eq_normalCircle (s : Rat) (edge normal : Q3) (R T : Rat) :
    physicalNormal s (stellarSide (s*s) edge normal R T) =
      normalCircle (physicalPoint s edge) (physicalNormal s normal) (s*R*T) := by
  have hden := normalCircle_denominator (physicalPoint s edge) (s*R*T)
  apply q3_ext <;>
    unfold physicalNormal physicalPoint stellarSide normalCircle add3 scale3 sq3 dot3 cross3 at * <;>
    grind

/-- Kernel theorem for the arbitrary-relief side unit normal used in the code. -/
theorem stellarSide_unit (s : Rat) (edge normal : Q3) (R T : Rat)
    (hn : sq3 (physicalNormal s normal) = 1)
    (he : dot3 (physicalPoint s edge) (physicalNormal s normal) = 0) :
    sq3 (physicalNormal s (stellarSide (s*s) edge normal R T)) = 1 := by
  rw [stellarSide_eq_normalCircle]
  exact normalCircle_unit _ _ _ hn he

/-- Kernel theorem for inherited-edge incidence of that actual formula. -/
theorem stellarSide_tangent (s : Rat) (edge normal : Q3) (R T : Rat)
    (he : dot3 (physicalPoint s edge) (physicalNormal s normal) = 0) :
    dot3 (physicalNormal s (stellarSide (s*s) edge normal R T))
      (physicalPoint s edge) = 0 := by
  rw [stellarSide_eq_normalCircle]
  exact normalCircle_tangent _ _ _ he

/-- The three inverse slopes used by the exact side-plane solve. -/
def inverseSlopeSum (s0 s1 s2 : Rat) : Rat := 1/s0 + 1/s1 + 1/s2

/-- Barycentric coordinates and vertical relief solve all three planes. -/
theorem side_plane_solve (s0 s1 s2 R : Rat)
    (h0 : s0 ≠ 0) (h1 : s1 ≠ 0) (h2 : s2 ≠ 0)
    (hS : inverseSlopeSum s0 s1 s2 ≠ 0) :
    let S := inverseSlopeSum s0 s1 s2
    let l0 := (1/s0)/S
    let l1 := (1/s1)/S
    let l2 := (1/s2)/S
    let r := R/S
    l0+l1+l2=1 ∧ r=R*s0*l0 ∧ r=R*s1*l1 ∧ r=R*s2*l2 := by
  dsimp only
  unfold inverseSlopeSum at *
  grind

/-- Reference values of one side, for both upper and lower normal signs. -/
theorem stellar_reference (beta A c : Rat)
    (hb : beta ≠ 0) (hA : A ≠ 0) (hc : c*c = 1) :
    let D := beta*A
    let T := c/(2*D)
    let Z := c
    (2*T*A/Z = 1/beta) ∧ (1/(2*T*A/Z) = beta) := by
  dsimp only
  have hc0 : c ≠ 0 := by intro h; subst c; grind
  grind

/-- Arbitrary relief remains an additive reference displacement. -/
theorem reference_plane_solve (b0 b1 b2 R : Rat)
    (hb : b0+b1+b2=1) :
    inverseSlopeSum (1/b0) (1/b1) (1/b2) = 1 ∧
    R / inverseSlopeSum (1/b0) (1/b1) (1/b2) = R := by
  unfold inverseSlopeSum
  grind

/-- Exact rational first jets; no real-analysis interpretation is asserted. -/
structure Jet where
  value : Rat
  slope : Rat
  deriving Repr, DecidableEq

def Jet.constant (r : Rat) : Jet := ⟨r,0⟩
def Jet.parameter : Jet := ⟨0,1⟩
def Jet.add (a b : Jet) : Jet := ⟨a.value+b.value,a.slope+b.slope⟩
def Jet.neg (a : Jet) : Jet := ⟨-a.value,-a.slope⟩
def Jet.mul (a b : Jet) : Jet :=
  ⟨a.value*b.value,a.slope*b.value+a.value*b.slope⟩
def Jet.inv (a : Jet) : Jet := ⟨1/a.value,-a.slope/(a.value*a.value)⟩
def Jet.div (a b : Jet) : Jet := a.mul b.inv

/-- A ratio has zero first jet when numerator and denominator scale equally. -/
theorem ratio_zero_jet (a b : Jet) (lambda : Rat)
    (hb : b.value ≠ 0)
    (ha : a.slope=lambda*a.value) (hb' : b.slope=lambda*b.value) :
    (a.div b).slope=0 := by
  unfold Jet.div Jet.mul Jet.inv
  grind

/-- The exact cancellation in the stellar slope calculation.
`T'/T`, `A'/A`, and `Z'/Z` are its algebraically calculated factors. -/
theorem stellar_slope_cancellation (G2 rK chi : Rat) :
    (-G2-rK-chi/4) + G2/2 - (-G2/2-rK-chi/4) = 0 := by
  grind

/-- A product divided by a third jet has zero slope for the actual factors. -/
theorem stellar_slope_zero_jet (T A Z : Jet) (G2 rK chi : Rat)
    (hZ : Z.value ≠ 0)
    (hT : T.slope=(-G2-rK-chi/4)*T.value)
    (hA : A.slope=(G2/2)*A.value)
    (hZ' : Z.slope=(-G2/2-rK-chi/4)*Z.value) :
    ((T.mul A).div Z).slope=0 := by
  unfold Jet.div Jet.mul Jet.inv
  grind

/-- Zero-slope inverse, used after each of the three corrected stellar sides. -/
theorem inverse_zero_jet (a : Jet) (h : a.slope=0) : (a.inv).slope=0 := by
  unfold Jet.inv
  simp [h] <;> grind

/-- Zero-slope algebra propagates through the actual barycentric plane solve. -/
theorem plane_solve_zero_jet (a b c R : Jet)
    (ha : a.slope=0) (hb : b.slope=0) (hc : c.slope=0) (hR : R.slope=0) :
    let S := (a.inv.add b.inv).add c.inv
    (a.inv.div S).slope=0 ∧ (b.inv.div S).slope=0 ∧
      (c.inv.div S).slope=0 ∧ (R.div S).slope=0 := by
  dsimp only
  unfold Jet.div Jet.mul Jet.inv Jet.add
  simp [ha,hb,hc,hR] <;> grind

/-- The separate rational unit-normal identity of the independent source planes. -/
theorem source_plane_unit (u gx gy f : Rat)
    (hden : 1 + u*(gx*gx+gy*gy)*f*f/4 ≠ 0) :
    let z := u*(gx*gx+gy*gy)*f*f/4
    u*((gx*f/(1+z))*(gx*f/(1+z))+(gy*f/(1+z))*(gy*f/(1+z))) +
      ((1-z)/(1+z))*((1-z)/(1+z)) = 1 := by
  dsimp only
  grind

end ConvexUnfolding.SectionB.RationalCircuitIdentities
