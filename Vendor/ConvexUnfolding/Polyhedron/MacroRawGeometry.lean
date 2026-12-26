module

public import ConvexUnfolding.Polyhedron.MacroRawData
public import ConvexUnfolding.Polyhedron.RawFacetCertificates

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Kernel integer verification of all fixed macro seed facets, retaining the exact
point/normal register association of the literal constructor trace. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroRawGeometry
open ConvexUnfolding.SectionC.RawCircuitTrace
open ConvexUnfolding.SectionC.RawFacetCertificates
open ConvexUnfolding.SectionC.MacroRawData
open ConvexUnfolding.SectionC.MacroCircuitData (pointRegisters normalRegisters faces proposedTrace)
open ConvexUnfolding.SectionB.RationalCircuitIdentities (Jet)
open ConvexUnfolding.SectionB.StellarBirthJet (J3)

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def zeroPoint : RawJ3 := ⟨RawJet.constant 0,RawJet.constant 0,RawJet.constant 0⟩
def jet3 (js : List RawJet) (ids : Nat×Nat×Nat) : RawJ3 :=
  ⟨js[ids.1]?.getD (RawJet.constant 0),js[ids.2.1]?.getD (RawJet.constant 0),
    js[ids.2.2]?.getD (RawJet.constant 0)⟩
def points (js : List RawJet) : List RawJ3 := pointRegisters.map (jet3 js)
def normals (js : List RawJet) : List RawJ3 := normalRegisters.map (jet3 js)
def facets (js : List RawJet) : List RawFacet :=
  let ps := points js
  (faces.zip (normals js)).map fun (f,n) =>
    ⟨ps[f.1]?.getD zeroPoint,ps[f.2.1]?.getD zeroPoint,ps[f.2.2]?.getD zeroPoint,n⟩

theorem zeroPoint_value : zeroPoint.value=⟨Jet.constant 0,Jet.constant 0,Jet.constant 0⟩ := by
  simp only [zeroPoint,RawJ3.value,constant_value]

theorem value_lookup (js : List RawJet) (i : Nat) :
    (js[i]?.getD (RawJet.constant 0)).value=(js.map RawJet.value)[i]?.getD (Jet.constant 0) := by
  rw [List.getElem?_map]
  have h := Option.getD_map RawJet.value (RawJet.constant 0) (js[i]?)
  rw [constant_value] at h
  exact h.symm

theorem jet3_value (js : List RawJet) (ids : Nat×Nat×Nat) :
    (jet3 js ids).value=MacroCircuitData.jet3 (js.map RawJet.value) ids := by
  unfold jet3 RawJ3.value MacroCircuitData.jet3
  rw [value_lookup,value_lookup,value_lookup]

theorem points_values (js : List RawJet) :
    (points js).map RawJ3.value=MacroCircuitData.points (js.map RawJet.value) := by
  unfold points MacroCircuitData.points
  rw [List.map_map]
  apply List.map_congr_left
  intro ids hi
  exact jet3_value js ids

theorem normals_values (js : List RawJet) :
    (normals js).map RawJ3.value=MacroCircuitData.normals (js.map RawJet.value) := by
  unfold normals MacroCircuitData.normals
  rw [List.map_map]
  apply List.map_congr_left
  intro ids hi
  exact jet3_value js ids

theorem point_lookup_value (js : List RawJet) (i : Nat) :
    ((points js)[i]?.getD zeroPoint).value=
      (MacroCircuitData.points (js.map RawJet.value))[i]?.getD
        ⟨Jet.constant 0,Jet.constant 0,Jet.constant 0⟩ := by
  rw [← points_values,List.getElem?_map,← zeroPoint_value]
  exact (Option.getD_map RawJ3.value zeroPoint ((points js)[i]?)).symm

theorem facets_values (js : List RawJet) :
    (facets js).map RawFacet.value=MacroCircuitData.facets (js.map RawJet.value) := by
  unfold facets MacroCircuitData.facets
  rw [← normals_values,List.zip_map_right,List.map_map,List.map_map]
  apply List.map_congr_left
  intro item hi
  rcases item with ⟨f,n⟩
  change RawFacet.value ⟨(points js)[f.1]?.getD zeroPoint,(points js)[f.2.1]?.getD zeroPoint,
      (points js)[f.2.2]?.getD zeroPoint,n⟩=_
  unfold RawFacet.value
  rw [point_lookup_value,point_lookup_value,point_lookup_value]
  rfl

theorem macro_good_checked : (facets rawPrefix51).all checkFacet=true := by
  decide +kernel

/-- The unchanged rational proposed macro facets satisfy the full existing jet
invariant. The separate trace theorem identifies them with actual execution. -/
theorem macro_good : ∀ f, f∈MacroCircuitData.facets proposedTrace → StellarHistoryJet.Good f := by
  intro f hf
  change f∈MacroCircuitData.facets MacroCircuitData.tracePrefix51 at hf
  rw [← rawPrefix_value51,← facets_values] at hf
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
  exact facet_sound r ((List.all_eq_true.mp macro_good_checked) r hr)

end ConvexUnfolding.SectionC.MacroRawGeometry
