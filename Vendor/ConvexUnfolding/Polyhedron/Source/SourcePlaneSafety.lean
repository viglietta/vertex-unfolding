module

public import ConvexUnfolding.Polyhedron.Source.SourcePlaneLiteral

/-! Copyright (c) 2026 Robert D. Barish.
Apache-2.0. Ordinary safety of every operation in the actual independent
source-plane expressions. Inverse regularity is extracted from the literal
partial expression, rather than postulated as a correctness field. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.SourcePlaneLiteral
open Lean.Grind
open ConvexUnfolding.RationalArea
open DividedDifference ExprSafety PointwiseEvaluation MacroPointwisePrimitives

theorem normal_defined (s gx gy : Rat) : (normal gx gy).DefinedAt (s*s) := by
  have hd := horizontal_denominator s gx gy (1-(s*s)*(gx*gx+gy*gy)/4)
  have h4 : (4:Rat)≠0 := by decide
  simp only [normal,E3.DefinedAt,defined_div,defined_sub,
    value_add,value_mul,value_sub,value_div,value_param,value_const,value_four,
    value_one,DefinedAt]
  simp only [true_and,and_true]
  grind

/-- The point's emitted division forces precisely its actual two-plane
determinant to be nonzero, as well as ordinary safety of both full planes. -/
theorem intersection_defined_iff (u : Rat) (a b : E3) :
    (intersection a b).DefinedAt u ↔
      a.DefinedAt u ∧ b.DefinedAt u ∧ value u (planeDet a b)≠0 := by
  simp only [intersection,E3.DefinedAt,defined_add,defined_div,
    defined_sub,value_two,DefinedAt,planeDet]
  grind

theorem sourcePoint_defined_iff (s gx gy hx hy : Rat) :
    (sourcePoint gx gy hx hy).DefinedAt (s*s) ↔
      (normalValue (s*s) gx gy).y*(normalValue (s*s) hx hy).z-
      (normalValue (s*s) gx gy).z*(normalValue (s*s) hx hy).y≠0 := by
  rw [sourcePoint,intersection_defined_iff,planeDet_value,normal_value,normal_value]
  exact ⟨fun h => h.2.2,fun h =>
    ⟨normal_defined s gx gy,normal_defined s hx hy,h⟩⟩

theorem sourcePoint_incidence (s gx gy hx hy : Rat)
    (hd : (sourcePoint gx gy hx hy).DefinedAt (s*s)) :
    dot3 ((sourcePoint gx gy hx hy).value (s*s)) (normalValue (s*s) gx gy)=0 ∧
    dot3 ((sourcePoint gx gy hx hy).value (s*s)) (normalValue (s*s) hx hy)=0 := by
  rw [sourcePoint_value]
  exact intersection_incidence _ _ ((sourcePoint_defined_iff s gx gy hx hy).mp hd)

end ConvexUnfolding.SectionC.SourcePlaneLiteral
