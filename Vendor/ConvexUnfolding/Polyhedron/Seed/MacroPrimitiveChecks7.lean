module

public import ConvexUnfolding.Polyhedron.Seed.MacroPrimitiveData
public import ConvexUnfolding.Polyhedron.Seed.MacroProgramTree

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Untrusted pattern metadata is checked against the unchanged literal macro.
No geometric identity is accepted as a certificate field. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroPrimitiveData
open ConvexUnfolding.SectionC.CircuitPattern
open ConvexUnfolding.SectionC.MacroPrimitivePatterns
open ConvexUnfolding.SectionC.MacroCircuitData (program)
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem height_inverse_checked : program[57]?=some (.inverse 50) := by rw [← pget_eq]; decide +kernel
theorem rim8_inverse_checked : program[237]?=some (.inverse 219) := by rw [← pget_eq]; decide +kernel
theorem rim6_inverse_checked : program[876]?=some (.inverse 862) := by rw [← pget_eq]; decide +kernel
theorem intersection0_inverse_checked : program[591]?=some (.inverse 586) := by rw [← pget_eq]; decide +kernel
theorem intersection1_inverse_checked : program[821]?=some (.inverse 816) := by rw [← pget_eq]; decide +kernel
theorem intersection2_inverse_checked : program[1229]?=some (.inverse 1224) := by rw [← pget_eq]; decide +kernel
theorem intersection3_inverse_checked : program[1588]?=some (.inverse 1583) := by rw [← pget_eq]; decide +kernel
theorem reflected_point0_checked : checkPattern3 program p10 (reflectedPointPattern p0)=true := by rw [← checkPattern3T_eq]; decide +kernel

end ConvexUnfolding.SectionC.MacroPrimitiveData
