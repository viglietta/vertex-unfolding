module

public import ConvexUnfolding.Polyhedron.Seed.MacroPrimitiveData
public import ConvexUnfolding.Polyhedron.MacroCircuitLift

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Exact association of ordinary-value macro facets with the unchanged register
and face lists, plus the geometry of the closing reflection. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroSeedFacets
open Lean.Grind
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionB.RationalCircuitIdentities
open ConvexUnfolding.SectionC.CircuitProgram
open ConvexUnfolding.SectionC.CircuitPattern
open ConvexUnfolding.SectionC.MacroPrimitiveData
open ConvexUnfolding.SectionC.MacroPointwisePrimitives
open ConvexUnfolding.SectionC.PointwiseEvaluation

abbrev GeoFacet := PointwiseStellarAlgebra.Facet

def PlaneGood (s : Rat) (f : GeoFacet) : Prop :=
  sq3 (physicalNormal s f.normal)=1 ∧ Tangent f.normal f.p0 f.p1 ∧ Tangent f.normal f.p0 f.p2

def upperFacets (V : Nat → Rat) : List GeoFacet := [
  ⟨vector V p0,vector V p1,vector V p2,vector V n0⟩,
  ⟨vector V p0,vector V p3,vector V p4,vector V n1⟩,
  ⟨vector V p0,vector V p9,vector V p3,vector V n2⟩,
  ⟨vector V p0,vector V p4,vector V p1,vector V n3⟩,
  ⟨vector V p1,vector V p5,vector V p6,vector V n4⟩,
  ⟨vector V p1,vector V p4,vector V p5,vector V n5⟩,
  ⟨vector V p1,vector V p6,vector V p2,vector V n6⟩,
  ⟨vector V p2,vector V p7,vector V p8,vector V n7⟩,
  ⟨vector V p2,vector V p6,vector V p7,vector V n8⟩,
  ⟨vector V p2,vector V p9,vector V p0,vector V n9⟩,
  ⟨vector V p2,vector V p8,vector V p9,vector V n10⟩,
  ⟨vector V p9,vector V p8,vector V p3,vector V n11⟩]

def lowerFacets (V : Nat → Rat) : List GeoFacet := [
  ⟨vector V p10,vector V p12,vector V p11,vector V n12⟩,
  ⟨vector V p10,vector V p4,vector V p3,vector V n13⟩,
  ⟨vector V p10,vector V p3,vector V p13,vector V n14⟩,
  ⟨vector V p10,vector V p11,vector V p4,vector V n15⟩,
  ⟨vector V p11,vector V p6,vector V p5,vector V n16⟩,
  ⟨vector V p11,vector V p5,vector V p4,vector V n17⟩,
  ⟨vector V p11,vector V p12,vector V p6,vector V n18⟩,
  ⟨vector V p12,vector V p8,vector V p7,vector V n19⟩,
  ⟨vector V p12,vector V p7,vector V p6,vector V n20⟩,
  ⟨vector V p12,vector V p10,vector V p13,vector V n21⟩,
  ⟨vector V p12,vector V p13,vector V p8,vector V n22⟩,
  ⟨vector V p13,vector V p3,vector V p8,vector V n23⟩]

def reflectedFacet (f : GeoFacet) : GeoFacet :=
  ⟨reflectedPoint f.p0,reflectedPoint f.p2,reflectedPoint f.p1,reflectedNormal f.normal⟩

theorem reflection_good (s : Rat) (f : GeoFacet) (h : PlaneGood s f) : PlaneGood s (reflectedFacet f) :=
  ⟨reflected_unit s f.normal h.1,reflected_tangent f.normal f.p0 f.p2 h.2.2,
    reflected_tangent f.normal f.p0 f.p1 h.2.1⟩

/-- The theorem concerns exactly the actually lifted face list, including the
lower-face ordering and its normal pairing, rather than a relabelled body. -/
theorem actual_facets_values (u : Rat) (env : List Node) :
    (MacroCircuitLift.facets env).map (fun f => f.value u)=
      upperFacets (fun i => PointwiseEvaluation.value u (MacroCircuitLift.expressionAt env i)) ++
      lowerFacets (fun i => PointwiseEvaluation.value u (MacroCircuitLift.expressionAt env i)) := rfl

end ConvexUnfolding.SectionC.MacroSeedFacets
