module

public import ConvexUnfolding.Polyhedron.Generator.GuardCoefficients0
public import ConvexUnfolding.Polyhedron.Generator.GuardCoefficients1
public import ConvexUnfolding.Polyhedron.Generator.GuardCoefficients2
public import ConvexUnfolding.Polyhedron.Generator.GuardCoefficients3
public import ConvexUnfolding.Polyhedron.Generator.GuardCoefficients4
public import ConvexUnfolding.Polyhedron.Generator.GuardCoefficients5
public import ConvexUnfolding.Polyhedron.Generator.GuardCoefficients6
public import ConvexUnfolding.Polyhedron.Generator.GuardCoefficients7
public import ConvexUnfolding.Polyhedron.Generator.GuardCoefficients8

/-! Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
-/

@[expose] public section
namespace ConvexUnfolding.SectionC.FixedGuardData
open CyclicHistory HistoryPlan

def coefficients : List Coefficients :=
  coefficients0++coefficients1++coefficients2++coefficients3++coefficients4++coefficients5++coefficients6++coefficients7++coefficients8

theorem coefficients_checked :
    (coefficients.all fun c => decide c.Positive)=true := by
  simp only [coefficients,List.all_append,coefficients0_checked,coefficients1_checked,coefficients2_checked,coefficients3_checked,coefficients4_checked,coefficients5_checked,coefficients6_checked,coefficients7_checked,coefficients8_checked,Bool.true_and]

theorem coefficients_positive : ∀ c, c∈coefficients → c.Positive := by
  have h := List.all_eq_true.mp coefficients_checked
  intro c hc
  exact of_decide_eq_true (h c hc)

theorem coefficients_length : coefficients.length=71 := by decide +kernel

end ConvexUnfolding.SectionC.FixedGuardData
