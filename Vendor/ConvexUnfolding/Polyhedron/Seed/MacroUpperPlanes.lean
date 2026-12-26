module

public import ConvexUnfolding.Polyhedron.Seed.MacroPrimitiveSoundness
public import ConvexUnfolding.Polyhedron.Seed.MacroConstantIdentities

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Actual root values and all three horizontal seed normal circles. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroUpperPlanes
open Lean.Grind
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionB.RationalCircuitIdentities
open ConvexUnfolding.SectionC.CircuitPattern
open ConvexUnfolding.SectionC.MacroPointwisePrimitives
open ConvexUnfolding.SectionC.MacroPrimitivePatterns
open ConvexUnfolding.SectionC.MacroPrimitiveSoundness
open ConvexUnfolding.SectionC.MacroPrimitiveData
open ConvexUnfolding.SectionC.MacroConstantIdentities
open ConvexUnfolding.SectionC.MacroSeedFacets
open ConvexUnfolding.SectionC.MacroCircuitData (program)

theorem basic_constants (u : Rat) (V : Nat → Rat) (hL : Layout program u V) :
    V 1=0 ∧ V 8=1 ∧ V 14=1/2 ∧ V 64= -1 :=
  ⟨hL 1 (.constant 0) constant_1,hL 8 (.constant 1) constant_8,
    hL 14 (.constant (1/2)) constant_14,hL 64 (.constant (-1)) constant_64⟩

theorem root_values (u : Rat) (V : Nat → Rat) (hL : Layout program u V) :
    vector V p0=⟨0,0,0⟩ ∧ vector V p1=⟨1,0,0⟩ ∧ vector V p2=⟨1/2,V 17,0⟩ := by
  have hc := basic_constants u V hL
  have h0 := checkPattern3_sound program u V hL p0 _ root0_checked
  have h1 := checkPattern3_sound program u V hL p1 _ root1_checked
  have h2 := checkPattern3_sound program u V hL p2 _ root2_checked
  rewrite [rootRegister_value,hc.1] at h0
  rewrite [rootRegister_value,hc.2.1,hc.1] at h1
  rewrite [rootRegister_value,hc.2.2.1] at h2
  exact ⟨h0,h1,h2⟩

theorem vertical_face (s : Rat) (V : Nat → Rat) (hL : Layout program (s*s) V) :
    PlaneGood s ⟨vector V p0,vector V p1,vector V p2,vector V n0⟩ := by
  have hn := checkPattern3_sound program (s*s) V hL n0 _ vertical_checked
  rewrite [vertical_value] at hn
  have hr := root_values (s*s) V hL
  unfold PlaneGood
  change Unit s (vector V n0) ∧ Tangent (vector V n0) (vector V p0) (vector V p1) ∧
    Tangent (vector V n0) (vector V p0) (vector V p2)
  rewrite [hn,hr.1,hr.2.1,hr.2.2]
  unfold MacroPrimitiveSoundness.Unit sq3 physicalNormal Tangent dot3 sub3
  grind

theorem horizontal0_geometry (s : Rat) (V : Nat → Rat) (hL : Layout program (s*s) V) :
    Unit s (vector V n9) ∧ Tangent (vector V n9) (vector V p0) (vector V p2) := by
  have hr := root_values (s*s) V hL
  have hb := basic_constants (s*s) V hL
  have hg := horizontal0_parameters (s*s) V hL
  have hq : h0_q.value (s*s) V=h0_gx.value (s*s) V*h0_gx.value (s*s) V+
      h0_gy.value (s*s) V*h0_gy.value (s*s) V := hg.1
  apply checked_horizontal program s V hL h0_out h0_gx h0_gy h0_q true horizontal0_checked hq
  · rewrite [hr.1]; rfl
  · rewrite [hr.2.2]; rfl
  · change V 36*((vector V p2).x-(vector V p0).x)+V 41*((vector V p2).y-(vector V p0).y)=0
    rewrite [hr.1,hr.2.2]
    have h := hg.2
    rewrite [hb.2.2.1] at h
    grind

theorem horizontal1_geometry (s : Rat) (V : Nat → Rat) (hL : Layout program (s*s) V) :
    Unit s (vector V n3) ∧ Tangent (vector V n3) (vector V p0) (vector V p1) := by
  have hr := root_values (s*s) V hL
  have hb := basic_constants (s*s) V hL
  have hq := checkPattern_sound program (s*s) V hL 775 _ horizontal1_q_checked
  simp only [padd,pmul,patom] at hq
  have hx := checkPattern_sound program (s*s) V hL 768 _ horizontal1_gx_checked
  simp only [pdiv,pmul,pneg,patom] at hx
  have hgx : V 768=0 := by rewrite [hb.1] at hx; grind
  apply checked_horizontal program s V hL h1_out h1_gx h1_gy h1_q false horizontal1_checked hq
  · rewrite [hr.1]; rfl
  · rewrite [hr.2.1]; rfl
  · change V 768*((vector V p1).x-(vector V p0).x)+V 772*((vector V p1).y-(vector V p0).y)=0
    rewrite [hr.1,hr.2.1,hgx]
    grind

theorem horizontal2_geometry (s : Rat) (V : Nat → Rat) (hL : Layout program (s*s) V) :
    Unit s (vector V n6) ∧ Tangent (vector V n6) (vector V p1) (vector V p2) := by
  have hr := root_values (s*s) V hL
  have hb := basic_constants (s*s) V hL
  have hq := checkPattern_sound program (s*s) V hL 844 _ horizontal2_q_checked
  simp only [padd,pmul,patom] at hq
  have hx := checkPattern_sound program (s*s) V hL 837 _ horizontal2_gx_checked
  have hy := checkPattern_sound program (s*s) V hL 841 _ horizontal2_gy_checked
  simp only [pdiv,pmul,pneg,patom] at hx hy
  apply checked_horizontal program s V hL h2_out h2_gx h2_gy h2_q false horizontal2_checked hq
  · rewrite [hr.2.1]; rfl
  · rewrite [hr.2.2]; rfl
  · change V 837*((vector V p2).x-(vector V p1).x)+V 841*((vector V p2).y-(vector V p1).y)=0
    rewrite [hr.2.1,hr.2.2,hx,hy,hb.2.2.1]
    simp only [Rat.div_def]
    grind

end ConvexUnfolding.SectionC.MacroUpperPlanes
