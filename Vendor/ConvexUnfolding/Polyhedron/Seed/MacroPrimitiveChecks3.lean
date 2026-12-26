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

theorem circle5_edge_checked : checkPattern3 program c5_edge (differencePattern p8 p9)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem circle6_checked : checkPattern3 program c6_out (rotationPattern c6_edge c6_seed c6_T)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem circle6_edge_checked : checkPattern3 program c6_edge (differencePattern p3 p0)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem circle7_checked : checkPattern3 program c7_out (rotationPattern c7_edge c7_seed c7_T)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem circle7_edge_checked : checkPattern3 program c7_edge (differencePattern p3 p0)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem circle8_checked : checkPattern3 program c8_out (rotationPattern c8_edge c8_seed c8_T)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem circle8_edge_checked : checkPattern3 program c8_edge (differencePattern p6 p1)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem circle9_checked : checkPattern3 program c9_out (rotationPattern c9_edge c9_seed c9_T)=true := by rw [← checkPattern3T_eq]; decide +kernel

end ConvexUnfolding.SectionC.MacroPrimitiveData
