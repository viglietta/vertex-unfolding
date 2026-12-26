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

theorem circle9_edge_checked : checkPattern3 program c9_edge (differencePattern p6 p1)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem circle10_checked : checkPattern3 program c10_out (rotationPattern c10_edge c10_seed c10_T)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem circle10_edge_checked : checkPattern3 program c10_edge (differencePattern p4 p1)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem circle11_checked : checkPattern3 program c11_out (rotationPattern c11_edge c11_seed c11_T)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem circle11_edge_checked : checkPattern3 program c11_edge (differencePattern p4 p1)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem circle12_checked : checkPattern3 program c12_out (rotationPattern c12_edge c12_seed c12_T)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem circle12_edge_checked : checkPattern3 program c12_edge (differencePattern p8 p2)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem circle13_checked : checkPattern3 program c13_out (rotationPattern c13_edge c13_seed c13_T)=true := by rw [← checkPattern3T_eq]; decide +kernel

end ConvexUnfolding.SectionC.MacroPrimitiveData
