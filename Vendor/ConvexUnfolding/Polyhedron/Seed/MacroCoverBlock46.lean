module

public import ConvexUnfolding.Polyhedron.Seed.MacroCoverBlocks
public import ConvexUnfolding.Polyhedron.Seed.MacroCoverFast
public import ConvexUnfolding.Polyhedron.Seed.MacroCoverBlock45

/-! Copyright (c) 2026 Robert D. Barish.
Apache-2.0. Kernel-check dependency rows 1472 through 1503. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroDependencyLayout
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover_block46 : coverBlock46.all macroParentRow=true := by
  rw [← macroParentRowF_eq]; decide +kernel

theorem cover_prefix47 : coverPrefix47.all macroParentRow=true :=
  parent_append coverPrefix46 coverBlock46 cover_prefix46 cover_block46

end ConvexUnfolding.SectionC.MacroDependencyLayout
