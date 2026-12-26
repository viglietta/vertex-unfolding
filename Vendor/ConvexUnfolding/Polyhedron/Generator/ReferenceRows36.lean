module

public import ConvexUnfolding.Polyhedron.Generator.ReferenceOrderPredicates
public import ConvexUnfolding.Polyhedron.Generator.ReferenceOrderFast

/-! Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
Small exact kernel check for reference-order rows 1152 through 1183. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.ReferenceOrderChecks
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem reference_rows_36 : (List.range' 1152 32).all rowValid=true := by rw [← rowValidF_eq]; decide +kernel

end ConvexUnfolding.SectionC.ReferenceOrderChecks
