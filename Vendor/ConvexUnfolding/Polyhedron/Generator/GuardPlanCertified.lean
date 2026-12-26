module

public import ConvexUnfolding.Polyhedron.Generator.GuardLabelBlock0
public import ConvexUnfolding.Polyhedron.Generator.GuardLabelBlock1
public import ConvexUnfolding.Polyhedron.Generator.GuardLabelBlock2
public import ConvexUnfolding.Polyhedron.Generator.GuardLabelBlock3
public import ConvexUnfolding.Polyhedron.Generator.GuardLabelBlock4
public import ConvexUnfolding.Polyhedron.Generator.GuardLabelBlock5
public import ConvexUnfolding.Polyhedron.Generator.GuardLabelBlock6
public import ConvexUnfolding.Polyhedron.Generator.GuardLabelBlock7
public import ConvexUnfolding.Polyhedron.Generator.GuardLabelBlock8
public import ConvexUnfolding.Polyhedron.Generator.GuardLabelBlock9
public import ConvexUnfolding.Polyhedron.Generator.GuardLabelBlock10
public import ConvexUnfolding.Polyhedron.Generator.GuardLabelBlock11
public import ConvexUnfolding.Polyhedron.Generator.GuardLabelBlock12
public import ConvexUnfolding.Polyhedron.Generator.GuardLabelBlock13
public import ConvexUnfolding.Polyhedron.Generator.GuardCoefficientData

/-! Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
Exact finite certificates for the unchanged thirteen guards and three baseline
births. Both signs use their actual descriptor corner order. The variable
source-plane patch is deliberately absent. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.FixedGuardData
open CyclicHistory HistoryPlan

set_option maxRecDepth 20000

/-- The full plan is exactly the thirteen actual guard batches followed by
three baselines, with no coordinate or normal expression permutation. -/
theorem plan_addresses : plan.map Recipe.address=
  ((guardRecipes guard0 0).map Recipe.address)++
  ((guardRecipes guard1 1).map Recipe.address)++
  ((guardRecipes guard2 2).map Recipe.address)++
  ((guardRecipes guard3 3).map Recipe.address)++
  ((guardRecipes guard4 4).map Recipe.address)++
  ((guardRecipes guard5 5).map Recipe.address)++
  ((guardRecipes guard6 6).map Recipe.address)++
  ((guardRecipes guard7 7).map Recipe.address)++
  ((guardRecipes guard8 8).map Recipe.address)++
  ((guardRecipes guard9 9).map Recipe.address)++
  ((guardRecipes guard10 10).map Recipe.address)++
  ((guardRecipes guard11 11).map Recipe.address)++
  ((guardRecipes guard12 12).map Recipe.address)++
  (baselinePlan.map Recipe.address) := by
  simp only [plan,guardPlan,List.map_append,guards,List.zipIdx_cons,
    List.zipIdx_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]

/-- All 887 ordered parent triples occur at their selected current index.
The proof composes fourteen kernel-checked blocks of integer label replay. -/
theorem plan_label_replay : labelRun macroLabels (plan.map Recipe.address)=some labels14 := by
  change labelRun labels0 (plan.map Recipe.address)=some labels14
  rw [plan_addresses]
  simp only [List.append_assoc]
  exact labelRun_append_success label_block0
    (labelRun_append_success label_block1
    (labelRun_append_success label_block2
    (labelRun_append_success label_block3
    (labelRun_append_success label_block4
    (labelRun_append_success label_block5
    (labelRun_append_success label_block6
    (labelRun_append_success label_block7
    (labelRun_append_success label_block8
    (labelRun_append_success label_block9
    (labelRun_append_success label_block10
    (labelRun_append_success label_block11
    (labelRun_append_success label_block12 label_block13))))))))))))

/-- Current facet indices are derived from that actual successful label replay. -/
theorem plan_indices : indicesOk 24 (plan.map fun r => r.address.facetIndex)=true := by
  have h := (labelRun_indices macroLabels labels14 (plan.map Recipe.address) plan_label_replay).1
  have hc : macroLabels.length=24 := by decide +kernel
  rw [hc] at h
  simpa only [List.map_map,Function.comp_def] using h

theorem plan_birth_count : plan.length=887 := by decide +kernel
theorem guard_birth_count : guardPlan.length=13*68 := by decide +kernel
theorem baseline_birth_count : baselinePlan.length=3 := by decide +kernel
theorem final_face_count : labels14.length=1798 := by decide +kernel

theorem positive_template_replay :
    labelRun [(0,1,2)] positiveAddresses=some positiveFinal := by decide +kernel

theorem negative_template_replay :
    labelRun [(0,2,1)] negativeAddresses=some negativeFinal := by decide +kernel

theorem positive_descriptor_order :
    positiveAddresses.map (fun a => (a.parent,a.vertex))=templateParents := by decide +kernel

theorem negative_descriptor_order :
    negativeAddresses.map (fun a => (a.parent,a.vertex))=
      templateParents.map (fun (f,v) => ((f.1,f.2.2,f.2.1),v)) := by decide +kernel

/-- Every coefficient is an actual extracted entry; the total lookup's
fallback is unreachable in this fixed constructor. -/
theorem plan_coefficient_indices :
    ∀ r, r∈plan → r.coefficient<coefficients.length := by
  have h : (plan.all fun r => decide (r.coefficient<71))=true := by decide +kernel
  intro r hr
  rw [coefficients_length]
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

def fixedActions (relief : Nat → Rat) : List Action := actions coefficients relief 0 plan

theorem fixed_actions_count (relief : Nat → Rat) : (fixedActions relief).length=887 := by
  rw [fixedActions,actions_length,plan_birth_count]

theorem fixed_actions_indices (relief : Nat → Rat) :
    CyclicHistory.indicesAccepted 24 (fixedActions relief)=true := by
  rw [fixedActions,actions_indices]
  exact plan_indices

theorem fixed_actions_positive (relief : Nat → Rat) :
    ∀ a, a∈fixedActions relief → StellarOrientation.PositiveBirth a.birth :=
  actions_positive coefficients coefficients_positive relief 0 plan

end ConvexUnfolding.SectionC.FixedGuardData
