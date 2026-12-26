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
theorem label_block12 : labelRun labels12 ((guardRecipes guard12 12).map Recipe.address)=some labels13 :=
  labelRun_of_check _ _ _ (by decide +kernel)

end ConvexUnfolding.SectionC.FixedGuardData
