module

public import ConvexUnfolding.Polyhedron.MacroCircuitData

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Kernel check of the actual fixed macro's reference face orientations. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroAreaOrientation
open ConvexUnfolding.SectionC.MacroCircuitData
open ConvexUnfolding.SectionC.StellarHistoryJet
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem macro_area_positive_checked :
    (facets proposedTrace).all (fun f => decide (0<(area f).value))=true := by
  decide +kernel

theorem macro_area_positive :
    ∀ f, f∈facets proposedTrace → 0<(area f).value := by
  intro f hf
  have h := (List.all_eq_true.mp macro_area_positive_checked) f hf
  exact of_decide_eq_true h

end ConvexUnfolding.SectionC.MacroAreaOrientation
