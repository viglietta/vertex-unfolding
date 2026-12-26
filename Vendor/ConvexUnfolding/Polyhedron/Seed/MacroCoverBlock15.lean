module

public import ConvexUnfolding.Polyhedron.Seed.MacroCoverBlocks
public import ConvexUnfolding.Polyhedron.Seed.MacroCoverFast
public import ConvexUnfolding.Polyhedron.Seed.MacroCoverBlock14

/-! Copyright (c) 2026 Robert D. Barish.
Apache-2.0. Kernel-check dependency rows 480 through 511. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroDependencyLayout
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover_block15 : coverBlock15.all macroParentRow=true := by
  rw [← macroParentRowF_eq]; decide +kernel

theorem cover_prefix16 : coverPrefix16.all macroParentRow=true :=
  parent_append coverPrefix15 coverBlock15 cover_prefix15 cover_block15

end ConvexUnfolding.SectionC.MacroDependencyLayout
