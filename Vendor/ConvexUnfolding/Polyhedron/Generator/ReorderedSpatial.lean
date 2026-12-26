module

public import ConvexUnfolding.Polyhedron.Generator.ReorderedEmission

/-! Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
The actual reordered output gets its own computed body certificate. Its domain
alone supplies backward coverage and seed regularity; no additional original
history-domain or geometric correctness hypothesis is introduced. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.ReorderedSpatial
open CircuitProgram LiteralStellarBirth LiteralStellarHistory LiteralBodyCertificate
  StellarOrientation AnalyticCircuit PointwiseEvaluation PointwiseSpatialArea
  PointwiseStellarHistory MacroSeedSafety MacroSeedInputSafety MacroRawStellarConstruction
  CyclicHistory ReorderedEmission
open PairedHistory (Cell)

theorem macro_seed_oriented (env : List Node) (hr : run [] MacroCircuitData.program=some env) :
    ∀ f, f∈MacroCircuitLift.facets env → Oriented f := by
  obtain ⟨env',hr',_,hg⟩ := macro_execution
  have he : env'=env := Option.some.inj (hr'.symm.trans hr)
  cases he
  exact hg

theorem reordered_seed_safety {N : Nat} (env : List Node) (ss : List Action)
    (cs : List Cell) (hlen : cs.length=N) (forward backward : Fin N → Fin N)
    (turn : Fin N → Turn) (hinverse : ∀ i, forward (backward i)=i)
    (ho : CyclicHistory.history (MacroCircuitLift.facets env) ss=some (cs.map Cell.facet))
    (cert : Certificate) (hc : checkBody ((reorder cs hlen forward turn).map Cell.facet)=some cert)
    (u : Rat) (hu : InDomain cert.domain u) :
    ∀ f, f∈MacroCircuitLift.facets env → f.DefinedAt u ∧ value u f.normal.z≠0 := by
  have hd := body_defined _ cert hc u hu
  have hn := checked_normal_nonzero _ cert hc u hu
  have hcells := reorder_backward cs hlen forward backward turn hinverse
    (fun f => f.DefinedAt u ∧ value u f.normal.z≠0)
    (fun r f h => ⟨(rotate_defined_iff r f u).mp h.1,by simpa using h.2⟩)
    (fun c hm => ⟨hd c.facet (List.mem_map.mpr ⟨c,hm,rfl⟩),
      hn c.facet (List.mem_map.mpr ⟨c,hm,rfl⟩)⟩)
  apply CyclicHistory.history_backward (fun f => f.DefinedAt u ∧ value u f.normal.z≠0)
    (fun r f h => ⟨(rotate_defined_iff r f u).mp h.1,by simpa using h.2⟩)
    (fun f b h => ⟨PointwiseStellarHistory.split_defined_parent u f b (fun g hg => (h g hg).1),
      MacroSeedSafety.split_parent_normal_nonzero u f b (fun g hg => (h g hg).1)⟩)
    (MacroCircuitLift.facets env) ss (cs.map Cell.facet) ho
  intro f hf
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hf
  exact hcells c hc

theorem checked_reordered_spatial_area {N : Nat} (s : Rat) (env : List Node) (ss : List Action)
    (cs : List Cell) (hlen : cs.length=N) (forward backward : Fin N → Fin N)
    (turn : Fin N → Turn) (hinverse : ∀ i, forward (backward i)=i)
    (hr : run [] MacroCircuitData.program=some env)
    (ho : CyclicHistory.history (MacroCircuitLift.facets env) ss=some (cs.map Cell.facet))
    (cert : Certificate) (hc : checkBody ((reorder cs hlen forward turn).map Cell.facet)=some cert)
    (hu : InDomain cert.domain (s*s)) :
    ∀ f, f∈(reorder cs hlen forward turn).map Cell.facet →
      PointwiseStellarAlgebra.Good s (f.value (s*s)) ∧
      (physicalArea f).eval (s*s)=some (value (s*s) (physicalArea f)) ∧
      0<value (s*s) (physicalArea f) ∧ IsSpatialArea s f (value (s*s) (physicalArea f)) ∧
      ∀ A, IsSpatialArea s f A → A=value (s*s) (physicalArea f) := by
  have hsafe := reordered_seed_safety env ss cs hlen forward backward turn hinverse ho cert hc (s*s) hu
  have hseed := macro_seed_good_from_safety s env hr (fun f hf => (hsafe f hf).1)
    (fun f hf => (hsafe f hf).2)
  have hdref := body_defined _ cert hc (s*s) hu
  have hdcs := reorder_backward cs hlen forward backward turn hinverse (fun f => f.DefinedAt (s*s))
    (fun r f h => (rotate_defined_iff r f (s*s)).mp h)
    (fun c hc => hdref c.facet (List.mem_map.mpr ⟨c,hc,rfl⟩))
  have hd : ∀ f, f∈cs.map Cell.facet → f.DefinedAt (s*s) := by
    intro f hf
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hf
    exact hdcs c hc
  have hgood := CyclicHistory.history_pointwise s (MacroCircuitLift.facets env) ss (cs.map Cell.facet) hseed ho hd
  have href := reorder_forward cs hlen forward turn (fun f => PointwiseStellarAlgebra.Good s (f.value (s*s)))
    (fun r f h => rotate_pointwise r f s h)
    (fun c hc => hgood c.facet (List.mem_map.mpr ⟨c,hc,rfl⟩))
  have hgeom : ∀ f, f∈(reorder cs hlen forward turn).map Cell.facet →
      PointwiseStellarAlgebra.Good s (f.value (s*s)) := by
    intro f hf
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hf
    exact href c hc
  exact literal_history_spatial_area s _ [] _ cert hgeom rfl hc hu

theorem macro_reordered_certificate {N : Nat} (env : List Node) (ss : List Action)
    (cs : List Cell) (hlen : cs.length=N) (forward backward : Fin N → Fin N)
    (turn : Fin N → Turn) (hinverse : ∀ i, forward (backward i)=i)
    (hr : run [] MacroCircuitData.program=some env)
    (ho : CyclicHistory.history (MacroCircuitLift.facets env) ss=some (cs.map Cell.facet))
    (hb : ∀ a, a∈ss → PositiveBirth a.birth) :
    ∃ cert : Certificate,
      checkBody ((reorder cs hlen forward turn).map Cell.facet)=some cert ∧
      SemanticBounds ((reorder cs hlen forward turn).map Cell.facet) cert ∧
      ∀ s, InDomain cert.domain (s*s) →
        ∀ f, f∈(reorder cs hlen forward turn).map Cell.facet →
          PointwiseStellarAlgebra.Good s (f.value (s*s)) ∧
          (physicalArea f).eval (s*s)=some (value (s*s) (physicalArea f)) ∧
          0<value (s*s) (physicalArea f) ∧ IsSpatialArea s f (value (s*s) (physicalArea f)) ∧
          ∀ A, IsSpatialArea s f A → A=value (s*s) (physicalArea f) := by
  have ho' := CyclicHistory.history_oriented (MacroCircuitLift.facets env) ss (cs.map Cell.facet)
    (macro_seed_oriented env hr) hb ho
  have hor := reorder_forward cs hlen forward turn Oriented rotate_oriented
    (fun c hc => ho' c.facet (List.mem_map.mpr ⟨c,hc,rfl⟩))
  have hoRef : ∀ f, f∈(reorder cs hlen forward turn).map Cell.facet → Oriented f := by
    intro f hf
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hf
    exact hor c hc
  obtain ⟨cert,hc⟩ := checkBody_complete _ hoRef
  exact ⟨cert,hc,checkBody_sound _ cert hc,fun s hu =>
    checked_reordered_spatial_area s env ss cs hlen forward backward turn hinverse hr ho cert hc hu⟩

end ConvexUnfolding.SectionC.ReorderedSpatial
