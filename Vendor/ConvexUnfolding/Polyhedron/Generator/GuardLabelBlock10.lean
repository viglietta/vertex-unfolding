module

public import ConvexUnfolding.Polyhedron.Generator.GuardLabelData
public import ConvexUnfolding.Polyhedron.Generator.GuardLabelFast

/-! Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
-/

@[expose] public section
namespace ConvexUnfolding.SectionC.FixedGuardData
open CyclicHistory HistoryPlan

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem label_block10 : labelRun labels10 ((guardRecipes guard10 10).map Recipe.address)=some labels11 :=
  labelRun_of_check _ _ _ (by decide +kernel)

end ConvexUnfolding.SectionC.FixedGuardData
