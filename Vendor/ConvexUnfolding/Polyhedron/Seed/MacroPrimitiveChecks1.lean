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

theorem horizontal1_q_checked : checkPattern program 775 (Pattern.atom 768*Pattern.atom 768+Pattern.atom 772*Pattern.atom 772)=true := by rw [← checkPatternT_eq]; decide +kernel
theorem horizontal2_checked : checkPattern3 program h2_out (horizontalPattern h2_gx h2_gy h2_q false)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem horizontal2_gx_checked : checkPattern program 837 ((-Pattern.atom 832)*Pattern.atom 17/Pattern.atom 835)=true := by rw [← checkPatternT_eq]; decide +kernel
theorem horizontal2_gy_checked : checkPattern program 841 ((-Pattern.atom 832)*Pattern.atom 14/Pattern.atom 835)=true := by rw [← checkPatternT_eq]; decide +kernel
theorem horizontal2_q_checked : checkPattern program 844 (Pattern.atom 837*Pattern.atom 837+Pattern.atom 841*Pattern.atom 841)=true := by rw [← checkPatternT_eq]; decide +kernel
theorem circle0_checked : checkPattern3 program c0_out (rotationPattern c0_edge c0_seed c0_T)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem circle0_edge_checked : checkPattern3 program c0_edge (differencePattern p9 p2)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem circle1_checked : checkPattern3 program c1_out (rotationPattern c1_edge c1_seed c1_T)=true := by rw [← checkPattern3T_eq]; decide +kernel

end ConvexUnfolding.SectionC.MacroPrimitiveData
