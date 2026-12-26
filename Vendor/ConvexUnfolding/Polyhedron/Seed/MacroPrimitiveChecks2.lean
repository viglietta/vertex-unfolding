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

theorem circle1_edge_checked : checkPattern3 program c1_edge (differencePattern p9 p2)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem circle2_checked : checkPattern3 program c2_out (rotationPattern c2_edge c2_seed c2_T)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem circle2_edge_checked : checkPattern3 program c2_edge (differencePattern p9 p0)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem circle3_checked : checkPattern3 program c3_out (rotationPattern c3_edge c3_seed c3_T)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem circle3_edge_checked : checkPattern3 program c3_edge (differencePattern p9 p0)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem circle4_checked : checkPattern3 program c4_out (rotationPattern c4_edge c4_seed c4_T)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem circle4_edge_checked : checkPattern3 program c4_edge (differencePattern p8 p9)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem circle5_checked : checkPattern3 program c5_out (rotationPattern c5_edge c5_seed c5_T)=true := by rw [← checkPattern3T_eq]; decide +kernel

end ConvexUnfolding.SectionC.MacroPrimitiveData
