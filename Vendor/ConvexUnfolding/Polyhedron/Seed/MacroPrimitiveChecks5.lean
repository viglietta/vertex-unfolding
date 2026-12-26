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

theorem circle13_edge_checked : checkPattern3 program c13_edge (differencePattern p8 p2)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem circle14_checked : checkPattern3 program c14_out (rotationPattern c14_edge c14_seed c14_T)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem circle14_edge_checked : checkPattern3 program c14_edge (differencePattern p6 p2)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem circle15_checked : checkPattern3 program c15_out (rotationPattern c15_edge c15_seed c15_T)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem circle15_edge_checked : checkPattern3 program c15_edge (differencePattern p6 p2)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem height_checked : checkPattern3 program p9 (heightRegisterPattern h0_out 51 53)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem rim8_checked : checkPattern3 program p8 (rimPattern n10 p2 231)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem rim6_checked : checkPattern3 program p6 (rimPattern n6 p1 870)=true := by rw [← checkPattern3T_eq]; decide +kernel

end ConvexUnfolding.SectionC.MacroPrimitiveData
