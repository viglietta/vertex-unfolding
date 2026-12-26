module

public import ConvexUnfolding.Polyhedron.Generator.ReferenceOrderChecks
public import ConvexUnfolding.Polyhedron.Generator.ReorderedSpatial

/-! Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
Exact reference-order keyed emission, with an actual output body certificate
and its own ordinary spatial-area domain. The variable source splice remains
the separately specified modification of this fixed reference list. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.ReferenceEmission
open CircuitProgram LiteralStellarBirth LiteralBodyCertificate HistoryPlan CyclicHistory KeyedInterpreter
  LookupAssociation FixedGuardData FixedGuardConstruction FixedAssociation
  ReferenceOrderData ReferenceOrderChecks ReorderedEmission ReorderedSpatial
open PairedHistory (Cell)

set_option maxRecDepth 20000

def turn (i : Fin 1798) : Turn := (rowAt i.val).2

theorem terminal_lookup (i : Fin 1798) : labels14[i.val]?=some (terminalAt i.val) := by
  have hi : i.val<terminalArray.size := by rw [array_sizes.1]; exact i.isLt
  rw [←terminal_array,Array.getElem?_toList]
  simp only [terminalAt,Array.getElem?_eq_getElem hi,Option.getD_some]

theorem reference_lookup (i : Fin 1798) :
    referenceArray.toList[i.val]?=some (referenceAt i.val) := by
  have hi : i.val<referenceArray.size := by rw [array_sizes.2.1]; exact i.isLt
  rw [Array.getElem?_toList]
  simp only [referenceAt,Array.getElem?_eq_getElem hi,Option.getD_some]

theorem reference_list : (List.ofFn fun i : Fin 1798 => referenceAt i.val)=referenceArray.toList := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,Array.length_toList,array_sizes.2.1]
  · intro i h1 h2
    rw [List.getElem_ofFn]
    have hi : i<1798 := by simpa only [List.length_ofFn] using h1
    have hh := reference_lookup ⟨i,hi⟩
    rw [List.getElem?_eq_getElem h2] at hh
    exact (Option.some.inj hh).symm

theorem cellAt_labels (n : Nat) (cs : List Cell) (hlen : cs.length=1798)
    (hl : cs.map Cell.labels=labels14.map (mapLabels (sourceShift n))) (i : Fin 1798) :
    (cellAt cs hlen i).labels=mapLabels (sourceShift n) (terminalAt i.val) := by
  have hi : i.val<cs.length := by rw [hlen]; exact i.isLt
  have hc : cs[i.val]?=some (cellAt cs hlen i) := List.getElem?_eq_getElem hi
  have hh := congrArg (fun fs : List Labels => fs[i.val]?) hl
  simpa only [List.getElem?_map,hc,Option.map_some,terminal_lookup i,Option.some.injEq] using hh

theorem referenceCell_labels (n : Nat) (cs : List Cell) (hlen : cs.length=1798)
    (hl : cs.map Cell.labels=labels14.map (mapLabels (sourceShift n))) (i : Fin 1798) :
    (reorderCell cs hlen forward turn i).labels=mapLabels (sourceShift n) (referenceAt i.val) := by
  change rotateLabels (rowAt i.val).2 (cellAt cs hlen (forward i)).labels=_
  rw [cellAt_labels n cs hlen hl,rotateLabels_map]
  exact congrArg (mapLabels (sourceShift n)) (row_valid i.val i.isLt).2.2.2.2.symm

def referenceCells (cs : List Cell) (hlen : cs.length=1798) : List Cell :=
  reorder cs hlen forward turn

theorem referenceCells_labels (n : Nat) (cs : List Cell) (hlen : cs.length=1798)
    (hl : cs.map Cell.labels=labels14.map (mapLabels (sourceShift n))) :
    (referenceCells cs hlen).map Cell.labels=referenceArray.toList.map (mapLabels (sourceShift n)) := by
  simp only [referenceCells,reorder,List.map_ofFn,Function.comp_def]
  calc
    (List.ofFn fun i => (reorderCell cs hlen forward turn i).labels)=
        (List.ofFn fun i : Fin 1798 => mapLabels (sourceShift n) (referenceAt i.val)) :=
      congrArg List.ofFn (funext (referenceCell_labels n cs hlen hl))
    _ = (List.ofFn fun i : Fin 1798 => referenceAt i.val).map (mapLabels (sourceShift n)) :=
      (List.map_ofFn (f := fun i : Fin 1798 => referenceAt i.val)
        (g := mapLabels (sourceShift n))).symm
    _ = referenceArray.toList.map (mapLabels (sourceShift n)) := by rw [reference_list]

open AnalyticCircuit PointwiseEvaluation PointwiseSpatialArea MacroRawStellarConstruction

/-- The fixed constructor's independently keyed stores emit the exact literal
reference face order and exact reference corner order. The output has its own
computed analytic certificate, with no extra domain hypothesis. -/
theorem fixed_reference_spatial_body (n : Nat) (relief : Nat → Rat) :
    ∃ env : List Node, ∃ last : State, ∃ out : List EFacet, ∃ cert : Certificate,
      run [] MacroCircuitData.program=some env ∧
      KeyedInterpreter.history (MacroStores.initial env n) (fixedOperations n relief)=some last ∧
      readFaces last (referenceArray.toList.map (mapLabels (sourceShift n)))=some out ∧
      out.length=1798 ∧ checkBody out=some cert ∧ SemanticBounds out cert ∧
      ∀ s, InDomain cert.domain (s*s) → ∀ f, f∈out →
        PointwiseStellarAlgebra.Good s (f.value (s*s)) ∧
        (physicalArea f).eval (s*s)=some (value (s*s) (physicalArea f)) ∧
        0<value (s*s) (physicalArea f) ∧ IsSpatialArea s f (value (s*s) (physicalArea f)) ∧
        ∀ A, IsSpatialArea s f A → A=value (s*s) (physicalArea f) := by
  obtain ⟨env,hr,_,_⟩ := macro_execution
  obtain ⟨cs,last,_,hkey,hl,hcyclic,_,hframe,_,_,_⟩ := fixed_keyed_association env n relief
  have hlen : cs.length=1798 := by
    have h := congrArg List.length hl
    simpa only [List.length_map,final_face_count] using h
  have hread := reorder_readFaces last cs hlen forward turn hframe
  change readFaces last ((referenceCells cs hlen).map Cell.labels)=some ((referenceCells cs hlen).map Cell.facet) at hread
  rw [referenceCells_labels n cs hlen hl] at hread
  obtain ⟨cert,hc,hsem,harea⟩ := macro_reordered_certificate env (fixedActions relief) cs hlen forward backward turn
    forward_backward hr hcyclic (fixed_actions_positive relief)
  refine ⟨env,last,(referenceCells cs hlen).map Cell.facet,cert,hr,hkey,hread,?_,hc,hsem,harea⟩
  simp only [List.length_map,referenceCells,reorder_length]

open Lean.Grind Std PointwiseAreaTransfer ConvexUnfolding.RationalTriangleTransfer
variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem fixed_reference_field_spatial_body (n : Nat) (relief : Nat → Rat) :
    ∃ env : List Node, ∃ last : State, ∃ out : List EFacet, ∃ cert : Certificate,
      run [] MacroCircuitData.program=some env ∧
      KeyedInterpreter.history (MacroStores.initial env n) (fixedOperations n relief)=some last ∧
      readFaces last (referenceArray.toList.map (mapLabels (sourceShift n)))=some out ∧
      out.length=1798 ∧ checkBody out=some cert ∧ SemanticBounds out cert ∧
      ∀ s, InDomain cert.domain (s*s) → ∀ f, f∈out →
        0<embed (K:=K) (value (s*s) (physicalArea f)) ∧
        IsFieldSpatialArea s f (embed (K:=K) (value (s*s) (physicalArea f))) ∧
        ∀ A : K, IsFieldSpatialArea s f A → A=embed (value (s*s) (physicalArea f)) := by
  obtain ⟨env,last,out,cert,hr,hkey,hread,hlen,hc,hsem,harea⟩ := fixed_reference_spatial_body n relief
  refine ⟨env,last,out,cert,hr,hkey,hread,hlen,hc,hsem,?_⟩
  intro s hu f hf
  have h := harea s hu f hf
  exact spatial_area_transfer s f _ h.2.2.1 h.2.2.2.1

end ConvexUnfolding.SectionC.ReferenceEmission
