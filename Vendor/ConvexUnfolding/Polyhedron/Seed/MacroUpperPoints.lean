module

public import ConvexUnfolding.Polyhedron.Seed.MacroUpperPlanes

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Exact incidence of all macro plane solves, with divisors identified in the
actual instruction list and regularity supplied by checked output dependency. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroUpperPoints
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionC.CircuitPattern
open ConvexUnfolding.SectionC.MacroPointwisePrimitives
open ConvexUnfolding.SectionC.MacroPrimitivePatterns
open ConvexUnfolding.SectionC.MacroPrimitiveSoundness
open ConvexUnfolding.SectionC.MacroPrimitiveData
open ConvexUnfolding.SectionC.MacroUpperPlanes
open ConvexUnfolding.SectionC.MacroCircuitData (program)

abbrev Regular (V : Nat → Rat) : Prop :=
  ∀ i a : Nat, program[i]?=some (CircuitProgram.Instruction.inverse a) → V a≠0

theorem point9_incidence (u : Rat) (V : Nat → Rat) (hL : Layout program u V) (hR : Regular V) :
    Tangent (vector V n9) (vector V p0) (vector V p9) := by
  have hp := checked_height program u V hL p9 h0_out 51 53 height_checked
    (hR 57 50 height_inverse_checked)
  rewrite [(root_values u V hL).1]
  exact hp

theorem point8_incidence (u : Rat) (V : Nat → Rat) (hL : Layout program u V) (hR : Regular V) :
    Tangent (vector V n10) (vector V p2) (vector V p8) ∧ (vector V p8).z= -1 := by
  apply checked_rim program u V hL p8 n10 p2 231 rim8_checked
  · rewrite [(root_values u V hL).2.2]; rfl
  · exact hR 237 219 rim8_inverse_checked

theorem point6_incidence (u : Rat) (V : Nat → Rat) (hL : Layout program u V) (hR : Regular V) :
    Tangent (vector V n6) (vector V p1) (vector V p6) ∧ (vector V p6).z= -1 := by
  apply checked_rim program u V hL p6 n6 p1 870 rim6_checked
  · rewrite [(root_values u V hL).2.1]; rfl
  · exact hR 876 862 rim6_inverse_checked

theorem point3_incidences (u : Rat) (V : Nat → Rat) (hL : Layout program u V) (hR : Regular V) :
    Tangent (vector V n2) (vector V p0) (vector V p3) ∧
      Tangent (vector V n11) (vector V p9) (vector V p3) ∧ (vector V p3).z= -1 := by
  have hd := checkPattern_sound program u V hL 586 _ intersection0_den_checked
  simp only [psub,pmul,patom] at hd
  apply checked_intersection program u V hL p3 n2 p0 n11 p9 intersection0_checked
  change V 387*V 558-V 396*V 549≠0
  rewrite [← hd]
  exact hR 591 586 intersection0_inverse_checked

theorem point4_incidences (u : Rat) (V : Nat → Rat) (hL : Layout program u V) (hR : Regular V) :
    Tangent (vector V n1) (vector V p0) (vector V p4) ∧
      Tangent (vector V n3) (vector V p0) (vector V p4) ∧ (vector V p4).z= -1 := by
  have hd := checkPattern_sound program u V hL 816 _ intersection1_den_checked
  simp only [psub,pmul,patom] at hd
  apply checked_intersection program u V hL p4 n1 p0 n3 p0 intersection1_checked
  change V 745*V 793-V 754*V 789≠0
  rewrite [← hd]
  exact hR 821 816 intersection1_inverse_checked

theorem point5_incidences (u : Rat) (V : Nat → Rat) (hL : Layout program u V) (hR : Regular V) :
    Tangent (vector V n4) (vector V p1) (vector V p5) ∧
      Tangent (vector V n5) (vector V p1) (vector V p5) ∧ (vector V p5).z= -1 := by
  have hd := checkPattern_sound program u V hL 1224 _ intersection2_den_checked
  simp only [psub,pmul,patom] at hd
  apply checked_intersection program u V hL p5 n4 p1 n5 p1 intersection2_checked
  change V 1025*V 1196-V 1034*V 1187≠0
  rewrite [← hd]
  exact hR 1229 1224 intersection2_inverse_checked

theorem point7_incidences (u : Rat) (V : Nat → Rat) (hL : Layout program u V) (hR : Regular V) :
    Tangent (vector V n7) (vector V p2) (vector V p7) ∧
      Tangent (vector V n8) (vector V p2) (vector V p7) ∧ (vector V p7).z= -1 := by
  have hd := checkPattern_sound program u V hL 1583 _ intersection3_den_checked
  simp only [psub,pmul,patom] at hd
  apply checked_intersection program u V hL p7 n7 p2 n8 p2 intersection3_checked
  change V 1384*V 1555-V 1393*V 1546≠0
  rewrite [← hd]
  exact hR 1588 1583 intersection3_inverse_checked

end ConvexUnfolding.SectionC.MacroUpperPoints
