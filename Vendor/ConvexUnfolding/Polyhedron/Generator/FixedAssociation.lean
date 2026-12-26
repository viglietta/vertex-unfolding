module

public import ConvexUnfolding.Polyhedron.Generator.MacroStores

/-! Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
Unconditional payload/label association for all 887 fixed births, every
source-size label shift and every rational relief assignment. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.FixedAssociation
open ExprSafety CircuitProgram LiteralStellarBirth LiteralBodyCertificate
  HistoryPlan CyclicHistory KeyedInterpreter DictionaryAlgebra LabelTopology
  LookupAssociation HistoryAssociation FaceRenaming MacroStores
  FixedGuardData FixedGuardConstruction
open PairedHistory (Cell)

def fixedOperations (n : Nat) (relief : Nat → Rat) : List Operation :=
  (operations coefficients relief 0 plan).map (renameOperation (sourceShift n))

theorem fixed_operations_actions (n : Nat) (relief : Nat → Rat) :
    (fixedOperations n relief).map Operation.action=fixedActions relief := by
  rw [fixedOperations,renamed_actions,operations_actions]
  rfl

theorem fixed_operations_addresses (n : Nat) (relief : Nat → Rat) :
    (fixedOperations n relief).map Operation.address=
      (plan.map Recipe.address).map (relabelAddress (sourceShift n)) := by
  rw [fixedOperations,renamed_addresses,operations_addresses]

theorem fixed_operations_vertices (n : Nat) (relief : Nat → Rat) :
    (fixedOperations n relief).map (fun o => o.address.vertex)=
      (plan.map (fun r => r.address.vertex)).map (sourceShift n) := by
  rw [fixedOperations,renamed_vertices]
  have h := congrArg (fun as : List Address => as.map Address.vertex)
    (operations_addresses coefficients relief 0 plan)
  simpa only [List.map_map,Function.comp_def] using congrArg (List.map (sourceShift n)) h

theorem fixed_operations_fresh (n : Nat) (relief : Nat → Rat) :
    ((macroVertices.map (sourceShift n))++
      (fixedOperations n relief).map (fun o => o.address.vertex)).Nodup := by
  rw [fixed_operations_vertices,←List.map_append]
  exact fixed_vertex_labels_fresh.map (sourceShift n)
    (fun _ _ hne he => hne (sourceShift_injective n he))

theorem fixed_paired_execution (env : List Node) (n : Nat) (relief : Nat → Rat) :
    ∃ out : List Cell, PairedHistory.history (seedCells env n) (fixedOperations n relief)=some out ∧
      out.map Cell.labels=labels14.map (mapLabels (sourceShift n)) := by
  apply PairedHistory.history_exists
  rw [seed_labels,fixed_operations_addresses]
  exact fixed_label_replay_all_source_sizes n

/-- The final keyed stores and current labelled facets agree in every literal
point and normal expression. Initial store association and every fresh birth
are derived, rather than demanded as premises. -/
theorem fixed_keyed_association (env : List Node) (n : Nat) (relief : Nat → Rat) :
    ∃ out : List Cell, ∃ last : State,
      PairedHistory.history (seedCells env n) (fixedOperations n relief)=some out ∧
      KeyedInterpreter.history (initial env n) (fixedOperations n relief)=some last ∧
      out.map Cell.labels=labels14.map (mapLabels (sourceShift n)) ∧
      CyclicHistory.history (MacroCircuitLift.facets env) (fixedActions relief)=some (out.map Cell.facet) ∧
      readFaces last (out.map Cell.labels)=some (out.map Cell.facet) ∧
      Frame last out ∧ Simple out ∧ Distinct out ∧
      PointDomain last (allVertexLabels.map (sourceShift n)) := by
  obtain ⟨out,ho,hl⟩ := fixed_paired_execution env n relief
  obtain ⟨last,hkey,hframe,hs,hu,hd⟩ := history_refines (initial env n) (seedCells env n) out
    (fixedOperations n relief) (macroVertices.map (sourceShift n)) (initial_frame env n)
    (seed_simple env n) (seed_distinct env n) (initial_domain env n)
    (fixed_operations_fresh n relief) ho
  have hcyclic := PairedHistory.history_facets (seedCells env n) out (fixedOperations n relief) ho
  rw [seed_facets,fixed_operations_actions] at hcyclic
  refine ⟨out,last,ho,hkey,hl,hcyclic,readFaces_of_frame last out hframe,hframe,hs,hu,?_⟩
  simpa only [fixed_operations_vertices,allVertexLabels,List.map_append] using hd

open AnalyticCircuit PointwiseEvaluation PointwiseSpatialArea

/-- The independently keyed interpreter computes the same final expression
payloads as the proved fixed list construction. This output is currently read
in the certified terminal label order; reference-order emission is separate. -/
theorem fixed_keyed_spatial_body (n : Nat) (relief : Nat → Rat) :
    ∃ env : List Node, ∃ last : State, ∃ out : List EFacet, ∃ cert : Certificate,
      run [] MacroCircuitData.program=some env ∧
      KeyedInterpreter.history (initial env n) (fixedOperations n relief)=some last ∧
      readFaces last (labels14.map (mapLabels (sourceShift n)))=some out ∧
      out.length=1798 ∧ checkBody out=some cert ∧ SemanticBounds out cert ∧
      ∀ s, InDomain cert.domain (s*s) → ∀ f, f∈out →
        PointwiseStellarAlgebra.Good s (f.value (s*s)) ∧
        (physicalArea f).eval (s*s)=some (value (s*s) (physicalArea f)) ∧
        0<value (s*s) (physicalArea f) ∧ IsSpatialArea s f (value (s*s) (physicalArea f)) ∧
        ∀ A, IsSpatialArea s f A → A=value (s*s) (physicalArea f) := by
  obtain ⟨env,out,cert,hr,ho,hlen,hc,hsem,harea⟩ := fixed_guard_baseline_spatial_body relief
  obtain ⟨cells,last,_,hkey,hl,hcyclic,hread,_,_,_,_⟩ := fixed_keyed_association env n relief
  have he : cells.map Cell.facet=out := Option.some.inj (hcyclic.symm.trans ho)
  rw [hl,he] at hread
  exact ⟨env,last,out,cert,hr,hkey,hread,hlen,hc,hsem,harea⟩

end ConvexUnfolding.SectionC.FixedAssociation
