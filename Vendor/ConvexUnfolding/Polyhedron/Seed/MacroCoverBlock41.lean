module

public import ConvexUnfolding.Polyhedron.Seed.MacroCoverBlocks
public import ConvexUnfolding.Polyhedron.Seed.MacroCoverFast
public import ConvexUnfolding.Polyhedron.Seed.MacroCoverBlock40

/-! Copyright (c) 2026 Robert D. Barish.
Apache-2.0. Kernel-check dependency rows 1312 through 1343. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroDependencyLayout
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover_block41 : coverBlock41.all macroParentRow=true := by
  rw [← macroParentRowF_eq]; decide +kernel

theorem cover_prefix42 : coverPrefix42.all macroParentRow=true :=
  parent_append coverPrefix41 coverBlock41 cover_prefix41 cover_block41

end ConvexUnfolding.SectionC.MacroDependencyLayout
