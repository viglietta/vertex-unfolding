module

public import ConvexUnfolding.Polyhedron.Seed.MacroPointwisePrimitives

/-!
# Literal independently chosen rational-unit source planes

Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

The operation order is the unchanged `unit_graph_normal`, `solve2`, and source
point expression in the reference program. Reference gradients are
rational inputs; each source point uses two adjacent planes, independently
of the number of source vertices. No recursive point substitution occurs.
-/

@[expose] public section
namespace ConvexUnfolding.SectionC.SourcePlaneLiteral
open Lean.Grind
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionB.RationalCircuitIdentities
open DividedDifference ExprSafety PointwiseEvaluation MacroPointwisePrimitives

def normal (gx gy : Rat) : E3 :=
  let q := Expr.const (gx*gx+gy*gy)
  let f := 1-Expr.param*q/4
  let z := Expr.param*q*f*f/4
  ⟨Expr.const gx*f/(1+z),Expr.const gy*f/(1+z),(1-z)/(1+z)⟩

def planeDet (a b : E3) : Expr := a.y*b.z-a.z*b.y

def intersection (a b : E3) : E3 :=
  let d := planeDet a b
  let r := -a.x/2
  let t := -b.x/2
  ⟨Expr.const (1/2)+0*Expr.param,
    (r*b.z-a.z*t)/d,(a.y*t-r*b.y)/d⟩

def sourcePoint (gx gy hx hy : Rat) : E3 :=
  intersection (normal gx gy) (normal hx hy)

def normalValue (u gx gy : Rat) : Q3 :=
  horizontalNormal u gx gy (gx*gx+gy*gy) (1-u*(gx*gx+gy*gy)/4)

def intersectionValue (a b : Q3) : Q3 :=
  let d := a.y*b.z-a.z*b.y
  let r := -a.x/2
  let t := -b.x/2
  ⟨1/2,(r*b.z-a.z*t)/d,(a.y*t-r*b.y)/d⟩

theorem normal_value (u gx gy : Rat) :
    (normal gx gy).value u=normalValue u gx gy := by
  apply q3_ext <;>
    simp only [normal,E3.value,normalValue,horizontalNormal,value_const,value_sub,
      value_add,value_mul,value_div,value_param,value_one,value_four]

theorem planeDet_value (u : Rat) (a b : E3) :
    value u (planeDet a b)=(a.value u).y*(b.value u).z-(a.value u).z*(b.value u).y := by
  simp only [planeDet,value_sub,value_mul,E3.value]

theorem intersection_value (u : Rat) (a b : E3) :
    (intersection a b).value u=intersectionValue (a.value u) (b.value u) := by
  apply q3_ext <;>
    simp only [intersection,E3.value,intersectionValue,value_const,value_add,
      value_mul,value_param,value_zero,value_neg,value_div,value_two,value_sub,
      planeDet_value] <;> grind

theorem sourcePoint_value (u gx gy hx hy : Rat) :
    (sourcePoint gx gy hx hy).value u=
      intersectionValue (normalValue u gx gy) (normalValue u hx hy) := by
  simp only [sourcePoint,intersection_value,normal_value]

theorem normal_reference (gx gy : Rat) : normalValue 0 gx gy=⟨gx,gy,1⟩ := by
  apply q3_ext <;> unfold normalValue horizontalNormal <;> grind

theorem normal_unit (s gx gy : Rat) :
    sq3 (physicalNormal s (normalValue (s*s) gx gy))=1 :=
  horizontal_unit s gx gy (gx*gx+gy*gy) (1-(s*s)*(gx*gx+gy*gy)/4) rfl

theorem intersection_x (a b : Q3) : (intersectionValue a b).x=1/2 := rfl

theorem intersection_incidence (a b : Q3) (hd : a.y*b.z-a.z*b.y≠0) :
    dot3 (intersectionValue a b) a=0 ∧ dot3 (intersectionValue a b) b=0 := by
  constructor <;> unfold intersectionValue dot3 <;> grind

end ConvexUnfolding.SectionC.SourcePlaneLiteral
