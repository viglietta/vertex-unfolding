module

public import ConvexUnfolding.Polyhedron.PointwiseEvaluation

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Literal emitted normals and inverse-slope apex values at any ordinary parameter. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.PointwiseStellarValues
open Lean.Grind
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionB.RationalCircuitIdentities
open ConvexUnfolding.SectionC.DividedDifference
open ConvexUnfolding.SectionC.ExprSafety
open ConvexUnfolding.SectionC.LiteralStellarScalar
open ConvexUnfolding.SectionC.LiteralStellarBirth
open ConvexUnfolding.SectionC.PointwiseEvaluation
open ConvexUnfolding.SectionC.StellarHistoryJet (Birth)

 theorem scalar_z (u beta R : Rat) (A : Expr) (n e : E3) :
    value u (scalar beta R A n e).z=
      ((e.value u).x*(e.value u).x+(e.value u).y*(e.value u).y+
        u*(e.value u).z*(e.value u).z)*u*R*R*
        value u (scalar beta R A n e).T*value u (scalar beta R A n e).T := by
  change value u (edgeQ e*Expr.param*Expr.const R*Expr.const R*
    (scalar beta R A n e).T*(scalar beta R A n e).T)=_
  simp only [value_mul,value_param,value_const,edgeQ,value_add,E3.value]

 theorem scalar_Z (u beta R : Rat) (A : Expr) (n e : E3) :
    value u (scalar beta R A n e).Z=PointwiseStellarAlgebra.sideZ u (e.value u) (n.value u) R
      (value u (scalar beta R A n e).T) := by
  change value u ((1-(scalar beta R A n e).z)*n.z+
    2*Expr.param*Expr.const R*(scalar beta R A n e).T*(e.x*n.y-e.y*n.x))=_
  simp only [value_add,value_mul,value_sub,value_one,value_two,value_param,value_const,scalar_z,
    PointwiseStellarAlgebra.sideZ,E3.value]

 theorem scalar_slope (u beta R : Rat) (A : Expr) (n e : E3) :
    value u (scalar beta R A n e).slope=
      2*value u (scalar beta R A n e).T*value u A/value u (scalar beta R A n e).Z := by
  change value u (2*(scalar beta R A n e).T*A/(scalar beta R A n e).Z)=_
  simp only [value_div,value_mul,value_two]

 theorem scalar_normal (u beta R : Rat) (A : Expr) (n e : E3) :
    (scalar beta R A n e).normal.value u=
      stellarSide u (e.value u) (n.value u) R (value u (scalar beta R A n e).T) := by
  let out := scalar beta R A n e
  apply q3_ext
  · change value u (((1-out.z)*n.x+2*Expr.const R*out.T*(e.y*n.z-Expr.param*e.z*n.y))/(1+out.z))=_
    simp only [value_div,value_add,value_mul,value_sub,value_one,value_two,value_const,value_param,
      out,scalar_z,stellarSide,E3.value]
  · change value u (((1-out.z)*n.y+2*Expr.const R*out.T*(Expr.param*e.z*n.x-e.x*n.z))/(1+out.z))=_
    simp only [value_div,value_add,value_mul,value_sub,value_one,value_two,value_const,value_param,
      out,scalar_z,stellarSide,E3.value]
  · change value u (out.Z/(1+out.z))=_
    simp only [value_div,value_add,value_one,out,scalar_Z,scalar_z,
      stellarSide,PointwiseStellarAlgebra.sideZ,E3.value]

/-- Partial evaluation checks the actual Z divisor and exposes all normal inputs. -/
theorem scalar_slope_defined (u beta R : Rat) (A : Expr) (n e : E3)
    (h : DefinedAt u (scalar beta R A n e).slope) :
    value u (scalar beta R A n e).Z≠0 ∧ n.DefinedAt u := by
  have hT : DefinedAt u (scalar beta R A n e).T := h.1.1.2
  have hD : DefinedAt u (scalar beta R A n e).D := hT.1.2.1.2
  have hK : DefinedAt u (edgeK e n) := hD.2.2
  exact ⟨h.2.2,hK.1.2,hK.2.2,hT.1.1⟩

theorem coordinate_value (u : Rat) (l0 l1 l2 p0 p1 p2 : Expr) :
    value u (coordinate l0 l1 l2 p0 p1 p2)=
      value u l0*value u p0+value u l1*value u p1+value u l2*value u p2 := by
  simp only [coordinate,value_add,value_mul,value_zero]
  grind

theorem inverseSum_value (u : Rat) (s0 s1 s2 : Expr) :
    value u (inverseSum s0 s1 s2)=inverseSlopeSum (value u s0) (value u s1) (value u s2) := by
  simp only [inverseSum,inverseSlope,value_add,value_zero,value_div,value_one,inverseSlopeSum]
  grind

theorem weight_value (u : Rat) (s S : Expr) :
    value u (weight s S)=(1/value u s)/value u S := by
  simp only [weight,inverseSlope,value_div,value_one]

theorem apex_value (u : Rat) (p0 p1 p2 : E3) (s0 s1 s2 : Expr) (R : Rat) :
    let S := inverseSlopeSum (value u s0) (value u s1) (value u s2)
    (apex p0 p1 p2 s0 s1 s2 R).value u=
      PointwiseStellarAlgebra.apex ⟨p0.value u,p1.value u,p2.value u,⟨0,0,1⟩⟩
        ((1/value u s0)/S) ((1/value u s1)/S) ((1/value u s2)/S) (R/S) := by
  apply q3_ext <;>
    simp only [apex,E3.value,value_add,value_zero,value_div,value_const,coordinate_value,
      weight_value,inverseSum_value,PointwiseStellarAlgebra.apex] <;> grind

 theorem coordinate_defined (u : Rat) (l0 l1 l2 p0 p1 p2 : Expr)
    (h : DefinedAt u (coordinate l0 l1 l2 p0 p1 p2)) :
    DefinedAt u l0 ∧ DefinedAt u l1 ∧ DefinedAt u l2 ∧
    DefinedAt u p0 ∧ DefinedAt u p1 ∧ DefinedAt u p2 :=
  ⟨h.1.1.2.1,h.1.2.1,h.2.1,h.1.1.2.2,h.1.2.2,h.2.2⟩

/-- Defined ordinary apex values force every actual slope and reciprocal-sum
 denominator to be nonzero; these facts are not external certificate inputs. -/
theorem apex_defined (u : Rat) (p0 p1 p2 : E3) (s0 s1 s2 : Expr) (R : Rat)
    (h : (apex p0 p1 p2 s0 s1 s2 R).DefinedAt u) :
    p0.DefinedAt u ∧ p1.DefinedAt u ∧ p2.DefinedAt u ∧
    DefinedAt u s0 ∧ DefinedAt u s1 ∧ DefinedAt u s2 ∧
    value u s0≠0 ∧ value u s1≠0 ∧ value u s2≠0 ∧
    value u (inverseSum s0 s1 s2)≠0 := by
  have hx := coordinate_defined u _ _ _ _ _ _ h.1.1
  have hy := coordinate_defined u _ _ _ _ _ _ h.2.1.1
  have hz := coordinate_defined u _ _ _ _ _ _ h.2.2.1
  exact ⟨⟨hx.2.2.2.1,hy.2.2.2.1,hz.2.2.2.1⟩,
    ⟨hx.2.2.2.2.1,hy.2.2.2.2.1,hz.2.2.2.2.1⟩,
    ⟨hx.2.2.2.2.2,hy.2.2.2.2.2,hz.2.2.2.2.2⟩,
    hx.1.1.2.1,hx.2.1.1.2.1,hx.2.2.1.1.2.1,
    hx.1.1.2.2,hx.2.1.1.2.2,hx.2.2.1.1.2.2,hx.1.2.2⟩

/-- Backward safety is forced by the strict literal arithmetic, including all
parent normal components even when the parameter is zero. -/
theorem birthPoint_defined_parent (u : Rat) (f : EFacet) (b : Birth)
    (h : (birthPoint f b).DefinedAt u) : f.DefinedAt u := by
  have hA := apex_defined u f.p0 f.p1 f.p2 (side0 f b).slope (side1 f b).slope
    (side2 f b).slope b.relief h
  exact ⟨hA.1,hA.2.1,hA.2.2.1,
    (scalar_slope_defined u b.b0 b.relief (area f) f.normal (f.p2.sub f.p1) hA.2.2.2.1).2⟩

end ConvexUnfolding.SectionC.PointwiseStellarValues
