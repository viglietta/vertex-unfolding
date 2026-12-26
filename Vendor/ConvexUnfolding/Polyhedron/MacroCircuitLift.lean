module

public import ConvexUnfolding.Polyhedron.MacroCircuitData
public import ConvexUnfolding.Polyhedron.LiteralBodyCertificate

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
The fixed macro register layout lifts from the checked jet interpreter to its
literal rational expressions, preserving all point/normal/facet associations. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroCircuitLift
open ConvexUnfolding.SectionC.DividedDifference
open ConvexUnfolding.SectionC.ExprSafety
open ConvexUnfolding.SectionC.CircuitProgram
open ConvexUnfolding.SectionC.LiteralStellarBirth
open ConvexUnfolding.SectionC.StellarOrientation
open ConvexUnfolding.SectionB.RationalCircuitIdentities (Jet)
open ConvexUnfolding.SectionB.StellarBirthJet (J3)

def expressionAt (env : List Node) (i : Nat) : Expr :=
  (env[i]?).map Node.expression |>.getD (.const 0)

def expression3 (env : List Node) (ids : Nat×Nat×Nat) : E3 :=
  ⟨expressionAt env ids.1,expressionAt env ids.2.1,expressionAt env ids.2.2⟩

def points (env : List Node) : List E3 := MacroCircuitData.pointRegisters.map (expression3 env)
def normals (env : List Node) : List E3 := MacroCircuitData.normalRegisters.map (expression3 env)
def zeroPoint : E3 := ⟨.const 0,.const 0,.const 0⟩

def facets (env : List Node) : List EFacet :=
  let ps := points env
  (MacroCircuitData.faces.zip (normals env)).map fun (f,n) =>
    ⟨ps[f.1]?.getD zeroPoint,ps[f.2.1]?.getD zeroPoint,ps[f.2.2]?.getD zeroPoint,n⟩

theorem expressionAt_safe (env : List Node) (i : Nat)
    (hc : ∀ n, n∈env → n.Correct) : Safe (expressionAt env i) := by
  unfold expressionAt
  cases hg : env[i]? with
  | none => exact True.intro
  | some n =>
    have ha := hc n (List.mem_of_getElem? hg)
    have hs := (AnalyticCircuit.annotate_sound n.expression n.annotation ha).1
    exact (jet_safe n.expression n.annotation.jet hs).1

theorem expressionAt_jet (env : List Node) (i : Nat)
    (hc : ∀ n, n∈env → n.Correct) :
    totalJet (expressionAt env i)=(env.map nodeJet)[i]?.getD (Jet.constant 0) := by
  unfold expressionAt
  rw [List.getElem?_map]
  cases hg : env[i]? with
  | none => rfl
  | some n =>
    have ha := hc n (List.mem_of_getElem? hg)
    have hs := (AnalyticCircuit.annotate_sound n.expression n.annotation ha).1
    exact (jet_safe n.expression n.annotation.jet hs).2

theorem expression3_safe (env : List Node) (ids : Nat×Nat×Nat)
    (hc : ∀ n, n∈env → n.Correct) : (expression3 env ids).Safe :=
  ⟨expressionAt_safe env _ hc,expressionAt_safe env _ hc,expressionAt_safe env _ hc⟩

theorem expression3_jet (env : List Node) (ids : Nat×Nat×Nat)
    (hc : ∀ n, n∈env → n.Correct) :
    (expression3 env ids).jet=MacroCircuitData.jet3 (env.map nodeJet) ids := by
  unfold expression3 E3.jet MacroCircuitData.jet3
  rw [expressionAt_jet env _ hc,expressionAt_jet env _ hc,expressionAt_jet env _ hc]

theorem points_jets (env : List Node) (hc : ∀ n, n∈env → n.Correct) :
    (points env).map E3.jet=MacroCircuitData.points (env.map nodeJet) := by
  unfold points MacroCircuitData.points
  rw [List.map_map]
  apply List.map_congr_left
  intro ids hi
  exact expression3_jet env ids hc

theorem normals_jets (env : List Node) (hc : ∀ n, n∈env → n.Correct) :
    (normals env).map E3.jet=MacroCircuitData.normals (env.map nodeJet) := by
  unfold normals MacroCircuitData.normals
  rw [List.map_map]
  apply List.map_congr_left
  intro ids hi
  exact expression3_jet env ids hc

theorem point_lookup_jet (env : List Node) (i : Nat)
    (hc : ∀ n, n∈env → n.Correct) :
    ((points env)[i]?.getD zeroPoint).jet=
      (MacroCircuitData.points (env.map nodeJet))[i]?.getD
        ⟨Jet.constant 0,Jet.constant 0,Jet.constant 0⟩ := by
  rw [← points_jets env hc,List.getElem?_map]
  exact (Option.getD_map E3.jet zeroPoint ((points env)[i]?)).symm

theorem point_lookup_safe (env : List Node) (i : Nat)
    (hc : ∀ n, n∈env → n.Correct) : ((points env)[i]?.getD zeroPoint).Safe := by
  cases hg : (points env)[i]? with
  | none => exact ⟨True.intro,True.intro,True.intro⟩
  | some p =>
    obtain ⟨ids,hi,hp⟩ := List.mem_map.mp (List.mem_of_getElem? hg)
    subst p
    exact expression3_safe env ids hc

/-- The entire macro vertex-normal association is preserved, not only the
individual numerical coordinates. -/
theorem facets_jets (env : List Node) (hc : ∀ n, n∈env → n.Correct) :
    (facets env).map EFacet.jet=MacroCircuitData.facets (env.map nodeJet) := by
  unfold facets MacroCircuitData.facets
  rw [← normals_jets env hc,List.zip_map_right,List.map_map,List.map_map]
  apply List.map_congr_left
  intro item hi
  rcases item with ⟨f,n⟩
  change EFacet.jet ⟨(points env)[f.1]?.getD zeroPoint,(points env)[f.2.1]?.getD zeroPoint,
      (points env)[f.2.2]?.getD zeroPoint,n⟩=_
  unfold EFacet.jet
  rw [point_lookup_jet env _ hc,point_lookup_jet env _ hc,point_lookup_jet env _ hc]
  rfl

theorem facets_safe (env : List Node) (hc : ∀ n, n∈env → n.Correct) :
    ∀ f, f∈facets env → f.Safe := by
  intro f hf
  obtain ⟨⟨ids,n⟩,hi,he⟩ := List.mem_map.mp hf
  cases he
  have hnm := (List.of_mem_zip hi).2
  obtain ⟨nids,hni,hne⟩ := List.mem_map.mp hnm
  subst n
  exact ⟨point_lookup_safe env _ hc,point_lookup_safe env _ hc,point_lookup_safe env _ hc,
    expression3_safe env nids hc⟩

theorem facets_good (env : List Node) (hc : ∀ n, n∈env → n.Correct)
    (hg : ∀ f, f∈MacroCircuitData.facets (env.map nodeJet) → StellarHistoryJet.Good f) :
    ∀ f, f∈facets env → f.Good := by
  intro f hf
  have hfm : f.jet∈MacroCircuitData.facets (env.map nodeJet) := by
    rw [← facets_jets env hc]
    exact List.mem_map.mpr ⟨f,hf,rfl⟩
  exact ⟨facets_safe env hc f hf,hg f.jet hfm⟩

theorem facets_oriented (env : List Node) (hc : ∀ n, n∈env → n.Correct)
    (hg : ∀ f, f∈MacroCircuitData.facets (env.map nodeJet) → StellarHistoryJet.Good f)
    (hp : ∀ f, f∈MacroCircuitData.facets (env.map nodeJet) → 0<(StellarHistoryJet.area f).value) :
    ∀ f, f∈facets env → Oriented f := by
  intro f hf
  refine ⟨facets_good env hc hg f hf,?_⟩
  rw [area_jet]
  apply hp f.jet
  rw [← facets_jets env hc]
  exact List.mem_map.mpr ⟨f,hf,rfl⟩

end ConvexUnfolding.SectionC.MacroCircuitLift
