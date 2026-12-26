module

public import ConvexUnfolding.Polyhedron.Seed.MacroPrimitiveChecks
public import ConvexUnfolding.Polyhedron.Seed.MacroSeedFacets

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Checked literal patterns imply actual geometric primitive behavior. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroPrimitiveSoundness
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionB.RationalCircuitIdentities
open ConvexUnfolding.SectionC.CircuitProgram
open ConvexUnfolding.SectionC.CircuitPattern
open ConvexUnfolding.SectionC.MacroPointwisePrimitives
open ConvexUnfolding.SectionC.MacroPrimitivePatterns

abbrev Unit (s : Rat) (n : Q3) : Prop := sq3 (physicalNormal s n)=1

theorem checked_circle (p : List Instruction) (s : Rat) (V : Nat → Rat)
    (hL : Layout p (s*s) V) (e n out left right : Registers) (t : Nat)
    (hc : checkPattern3 p out (rotationPattern e n t)=true)
    (he : checkPattern3 p e (differencePattern left right)=true)
    (hu : Unit s (vector V n)) (ht : Tangent (vector V n) (vector V right) (vector V left)) :
    Unit s (vector V out) ∧ Tangent (vector V out) (vector V right) (vector V left) := by
  have heq := checkPattern3_sound p (s*s) V hL e (differencePattern left right) he
  rewrite [difference_value] at heq
  have hn := checkPattern3_sound p (s*s) V hL out (rotationPattern e n t) hc
  rewrite [rotation_value,heq] at hn
  rewrite [hn]
  exact ⟨rotation_unit s (sub3 (vector V left) (vector V right)) (vector V n) (V t) hu ht,
    rotation_incidence (s*s) (sub3 (vector V left) (vector V right)) (vector V n) (V t) ht⟩

theorem checked_horizontal (p : List Instruction) (s : Rat) (V : Nat → Rat)
    (hL : Layout p (s*s) V) (out : Registers) (gx gy q : Pattern) (swap : Bool)
    (hc : checkPattern3 p out (horizontalPattern gx gy q swap)=true)
    (hq : q.value (s*s) V=gx.value (s*s) V*gx.value (s*s) V+gy.value (s*s) V*gy.value (s*s) V)
    (a b : Q3) (ha : a.z=0) (hb : b.z=0)
    (hg : gx.value (s*s) V*(b.x-a.x)+gy.value (s*s) V*(b.y-a.y)=0) :
    Unit s (vector V out) ∧ Tangent (vector V out) a b := by
  have hn := checkPattern3_sound p (s*s) V hL out (horizontalPattern gx gy q swap) hc
  rewrite [horizontal_value] at hn
  rewrite [hn]
  exact ⟨horizontal_unit s _ _ _ _ hq,horizontal_tangent (s*s) _ _ _ _ a b ha hb hg⟩

theorem checked_height (p : List Instruction) (u : Rat) (V : Nat → Rat)
    (hL : Layout p u V) (out n : Registers) (x y : Nat)
    (hc : checkPattern3 p out (heightRegisterPattern n x y)=true)
    (hn : (vector V n).z≠0) : Tangent (vector V n) ⟨0,0,0⟩ (vector V out) := by
  have hp := checkPattern3_sound p u V hL out (heightRegisterPattern n x y) hc
  rewrite [heightRegister_value] at hp
  rewrite [hp]
  exact heightPoint_tangent (vector V n) (V x) (V y) hn

theorem checked_rim (p : List Instruction) (u : Rat) (V : Nat → Rat)
    (hL : Layout p u V) (out n a : Registers) (x : Nat)
    (hc : checkPattern3 p out (rimPattern n a x)=true)
    (ha : (vector V a).z=0) (hn : (vector V n).y≠0) :
    Tangent (vector V n) (vector V a) (vector V out) ∧ (vector V out).z= -1 := by
  have hp := checkPattern3_sound p u V hL out (rimPattern n a x) hc
  rewrite [rim_value] at hp
  rewrite [hp]
  exact ⟨rimPoint_tangent (vector V n) (vector V a) (V x) ha hn,rfl⟩

theorem checked_intersection (p : List Instruction) (u : Rat) (V : Nat → Rat)
    (hL : Layout p u V) (out n a m b : Registers)
    (hc : checkPattern3 p out (intersectionPattern n a m b out.1)=true)
    (hd : (vector V n).x*(vector V m).y-(vector V n).y*(vector V m).x≠0) :
    Tangent (vector V n) (vector V a) (vector V out) ∧
    Tangent (vector V m) (vector V b) (vector V out) ∧ (vector V out).z= -1 := by
  have hp := checkPattern3_sound p u V hL out (intersectionPattern n a m b out.1) hc
  rewrite [intersection_value] at hp
  rewrite [hp]
  have h := intersection_tangent (vector V n) (vector V a) (vector V m) (vector V b) hd
  exact ⟨h.1,h.2,rfl⟩

end ConvexUnfolding.SectionC.MacroPrimitiveSoundness
