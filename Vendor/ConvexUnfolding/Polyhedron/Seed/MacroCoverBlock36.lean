module

public import ConvexUnfolding.Polyhedron.Seed.MacroCoverBlocks
public import ConvexUnfolding.Polyhedron.Seed.MacroCoverFast
public import ConvexUnfolding.Polyhedron.Seed.MacroCoverBlock35

/-! Copyright (c) 2026 Robert D. Barish.
Apache-2.0. Kernel-check dependency rows 1152 through 1183. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroDependencyLayout
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover_block36 : coverBlock36.all macroParentRow=true := by
  rw [← macroParentRowF_eq]; decide +kernel

theorem cover_prefix37 : coverPrefix37.all macroParentRow=true :=
  parent_append coverPrefix36 coverBlock36 cover_prefix36 cover_block36

end ConvexUnfolding.SectionC.MacroDependencyLayout
