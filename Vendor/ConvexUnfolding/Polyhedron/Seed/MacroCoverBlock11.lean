module

public import ConvexUnfolding.Polyhedron.Seed.MacroCoverBlocks
public import ConvexUnfolding.Polyhedron.Seed.MacroCoverFast
public import ConvexUnfolding.Polyhedron.Seed.MacroCoverBlock10

/-! Copyright (c) 2026 Robert D. Barish.
Apache-2.0. Kernel-check dependency rows 352 through 383. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroDependencyLayout
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover_block11 : coverBlock11.all macroParentRow=true := by
  rw [← macroParentRowF_eq]; decide +kernel

theorem cover_prefix12 : coverPrefix12.all macroParentRow=true :=
  parent_append coverPrefix11 coverBlock11 cover_prefix11 cover_block11

end ConvexUnfolding.SectionC.MacroDependencyLayout
