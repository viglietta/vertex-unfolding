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

theorem reflected_normal5_checked : checkPattern3 program n17 (reflectedNormalPattern n5)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem reflected_normal6_checked : checkPattern3 program n18 (reflectedNormalPattern n6)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem reflected_normal7_checked : checkPattern3 program n19 (reflectedNormalPattern n7)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem reflected_normal8_checked : checkPattern3 program n20 (reflectedNormalPattern n8)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem reflected_normal9_checked : checkPattern3 program n21 (reflectedNormalPattern n9)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem reflected_normal10_checked : checkPattern3 program n22 (reflectedNormalPattern n10)=true := by rw [← checkPattern3T_eq]; decide +kernel
theorem reflected_normal11_checked : checkPattern3 program n23 (reflectedNormalPattern n11)=true := by rw [← checkPattern3T_eq]; decide +kernel

end ConvexUnfolding.SectionC.MacroPrimitiveData
