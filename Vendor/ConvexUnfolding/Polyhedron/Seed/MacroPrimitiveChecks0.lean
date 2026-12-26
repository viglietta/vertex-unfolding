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

theorem root0_checked : checkPattern3 program p0 (rootRegisterPattern 1 1)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem root1_checked : checkPattern3 program p1 (rootRegisterPattern 8 1)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem root2_checked : checkPattern3 program p2 (rootRegisterPattern 14 17)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem vertical_checked : checkPattern3 program n0 verticalPattern=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem horizontal0_checked : checkPattern3 program h0_out (horizontalPattern h0_gx h0_gy h0_q true)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem horizontal1_checked : checkPattern3 program h1_out (horizontalPattern h1_gx h1_gy h1_q false)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem horizontal1_gx_checked : checkPattern program 768 ((-Pattern.atom 602)*Pattern.atom 1/Pattern.atom 17)=true := by rw [← checkPatternT_eq]; decide +kernel
theorem horizontal1_gy_checked : checkPattern program 772 ((-Pattern.atom 602)*Pattern.atom 64/Pattern.atom 17)=true := by rw [← checkPatternT_eq]; decide +kernel

end ConvexUnfolding.SectionC.MacroPrimitiveData
