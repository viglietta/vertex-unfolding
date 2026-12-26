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

theorem intersection0_checked : checkPattern3 program p3 (intersectionPattern (387,396,406) (3,5,6) (549,558,568) (60,62,58) 592)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem intersection0_den_checked : checkPattern program 586 (Pattern.atom 387*Pattern.atom 558-Pattern.atom 396*Pattern.atom 549)=true := by rw [← checkPatternT_eq]; decide +kernel
theorem intersection1_checked : checkPattern3 program p4 (intersectionPattern (745,754,764) (3,5,6) (789,793,798) (3,5,6) 822)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem intersection1_den_checked : checkPattern program 816 (Pattern.atom 745*Pattern.atom 793-Pattern.atom 754*Pattern.atom 789)=true := by rw [← checkPatternT_eq]; decide +kernel
theorem intersection2_checked : checkPattern3 program p5 (intersectionPattern (1025,1034,1044) (9,11,12) (1187,1196,1206) (9,11,12) 1230)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem intersection2_den_checked : checkPattern program 1224 (Pattern.atom 1025*Pattern.atom 1196-Pattern.atom 1034*Pattern.atom 1187)=true := by rw [← checkPatternT_eq]; decide +kernel
theorem intersection3_checked : checkPattern3 program p7 (intersectionPattern (1384,1393,1403) (15,18,19) (1546,1555,1565) (15,18,19) 1589)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem intersection3_den_checked : checkPattern program 1583 (Pattern.atom 1384*Pattern.atom 1555-Pattern.atom 1393*Pattern.atom 1546)=true := by rw [← checkPatternT_eq]; decide +kernel

end ConvexUnfolding.SectionC.MacroPrimitiveData
