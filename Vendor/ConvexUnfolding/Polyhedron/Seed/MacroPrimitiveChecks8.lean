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

theorem reflected_point1_checked : checkPattern3 program p11 (reflectedPointPattern p1)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem reflected_point2_checked : checkPattern3 program p12 (reflectedPointPattern p2)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem reflected_point3_checked : checkPattern3 program p13 (reflectedPointPattern p9)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem reflected_normal0_checked : checkPattern3 program n12 (reflectedNormalPattern n0)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem reflected_normal1_checked : checkPattern3 program n13 (reflectedNormalPattern n1)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem reflected_normal2_checked : checkPattern3 program n14 (reflectedNormalPattern n2)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem reflected_normal3_checked : checkPattern3 program n15 (reflectedNormalPattern n3)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem reflected_normal4_checked : checkPattern3 program n16 (reflectedNormalPattern n4)=true := by rw [← checkPattern3T_eq]; decide +kernel

end ConvexUnfolding.SectionC.MacroPrimitiveData
