module

public import ConvexUnfolding.Polyhedron.Seed.MacroSeedFacets
public import ConvexUnfolding.Polyhedron.Seed.MacroPrimitiveChecks

/-!
# Actual lower macro facets are the reflected upper facets

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0

The literal checked register patterns identify all reflected points and
normals. Fixed rim points and the unchanged face ordering then identify the
entire lower half with the reflected upper half, including its orientation.
-/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroSeedReflection

open ConvexUnfolding.RationalArea
open CircuitProgram CircuitPattern MacroPrimitiveData MacroPrimitivePatterns
  MacroPointwisePrimitives MacroSeedFacets

theorem reflected_point (u : Rat) (V : Nat → Rat)
    (hL : Layout MacroCircuitData.program u V) (dst src : Registers)
    (hc : checkPattern3 MacroCircuitData.program dst (reflectedPointPattern src)=true) :
    vector V dst=reflectedPoint (vector V src) :=
  (checkPattern3_sound _ u V hL dst _ hc).trans (reflectedPoint_value u V src)

theorem reflected_normal (u : Rat) (V : Nat → Rat)
    (hL : Layout MacroCircuitData.program u V) (dst src : Registers)
    (hc : checkPattern3 MacroCircuitData.program dst (reflectedNormalPattern src)=true) :
    vector V dst=reflectedNormal (vector V src) :=
  (checkPattern3_sound _ u V hL dst _ hc).trans (reflectedNormal_value u V src)

/-- Equality of the actual ordered lower-face list with the reflected
upper-face list, using the actual checked point/normal register patterns. -/
theorem lowerFacets_reflection (u : Rat) (V : Nat → Rat)
    (hL : Layout MacroCircuitData.program u V)
    (h3 : (vector V p3).z= -1) (h4 : (vector V p4).z= -1)
    (h5 : (vector V p5).z= -1) (h6 : (vector V p6).z= -1)
    (h7 : (vector V p7).z= -1) (h8 : (vector V p8).z= -1) :
    lowerFacets V=(upperFacets V).map reflectedFacet := by
  have hp10 := reflected_point u V hL p10 p0 reflected_point0_checked
  have hp11 := reflected_point u V hL p11 p1 reflected_point1_checked
  have hp12 := reflected_point u V hL p12 p2 reflected_point2_checked
  have hp13 := reflected_point u V hL p13 p9 reflected_point3_checked
  have hn12 := reflected_normal u V hL n12 n0 reflected_normal0_checked
  have hn13 := reflected_normal u V hL n13 n1 reflected_normal1_checked
  have hn14 := reflected_normal u V hL n14 n2 reflected_normal2_checked
  have hn15 := reflected_normal u V hL n15 n3 reflected_normal3_checked
  have hn16 := reflected_normal u V hL n16 n4 reflected_normal4_checked
  have hn17 := reflected_normal u V hL n17 n5 reflected_normal5_checked
  have hn18 := reflected_normal u V hL n18 n6 reflected_normal6_checked
  have hn19 := reflected_normal u V hL n19 n7 reflected_normal7_checked
  have hn20 := reflected_normal u V hL n20 n8 reflected_normal8_checked
  have hn21 := reflected_normal u V hL n21 n9 reflected_normal9_checked
  have hn22 := reflected_normal u V hL n22 n10 reflected_normal10_checked
  have hn23 := reflected_normal u V hL n23 n11 reflected_normal11_checked
  have hr3 := reflected_rim (vector V p3) h3
  have hr4 := reflected_rim (vector V p4) h4
  have hr5 := reflected_rim (vector V p5) h5
  have hr6 := reflected_rim (vector V p6) h6
  have hr7 := reflected_rim (vector V p7) h7
  have hr8 := reflected_rim (vector V p8) h8
  simp only [lowerFacets,upperFacets,List.map_cons,List.map_nil,reflectedFacet,
    hp10,hp11,hp12,hp13,hn12,hn13,hn14,hn15,hn16,hn17,hn18,hn19,hn20,hn21,hn22,hn23,
    hr3,hr4,hr5,hr6,hr7,hr8]

/-- Actual lower facets inherit unit-normal and both plane-incidence identities
from the actual upper facets through the proved geometric reflection. -/
theorem lower_good (s u : Rat) (V : Nat → Rat)
    (hL : Layout MacroCircuitData.program u V)
    (h3 : (vector V p3).z= -1) (h4 : (vector V p4).z= -1)
    (h5 : (vector V p5).z= -1) (h6 : (vector V p6).z= -1)
    (h7 : (vector V p7).z= -1) (h8 : (vector V p8).z= -1)
    (hg : ∀f, f∈upperFacets V → PlaneGood s f) :
    ∀f, f∈lowerFacets V → PlaneGood s f := by
  intro f hf
  rw [lowerFacets_reflection u V hL h3 h4 h5 h6 h7 h8] at hf
  obtain ⟨g,hg',rfl⟩ := List.mem_map.mp hf
  exact reflection_good s g (hg g hg')

end ConvexUnfolding.SectionC.MacroSeedReflection
