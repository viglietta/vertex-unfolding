module

public import ConvexUnfolding.Polyhedron.MacroRawBase
public import ConvexUnfolding.Polyhedron.MacroCircuitLift
public import ConvexUnfolding.Polyhedron.MacroAreaOrientation
public import ConvexUnfolding.Polyhedron.StellarHistoryTotal

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
The checked fixed macro and every indexed positive-barycentric stellar history
have actual literal arithmetic outputs and computed finite domain certificates. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroRawStellarConstruction
open ConvexUnfolding.SectionC.DividedDifference
open ConvexUnfolding.SectionC.CircuitProgram
open ConvexUnfolding.SectionC.LiteralStellarBirth
open ConvexUnfolding.SectionC.StellarOrientation
open ConvexUnfolding.SectionC.LiteralBodyCertificate
open ConvexUnfolding.SectionC.StellarHistoryTotal
open ConvexUnfolding.SectionC.StellarHistoryJet (Step)

/-- Literal macro execution exists and all its initial facets satisfy the
proved arithmetic/geometric invariant, with no initial-correctness premise. -/
theorem macro_execution : ∃ env : List Node,
    run [] MacroCircuitData.program=some env ∧
    env.map nodeJet=MacroCircuitData.proposedTrace ∧
    (∀ f, f∈MacroCircuitLift.facets env → Oriented f) := by
  obtain ⟨env,hr,hj⟩ := run_jet_lift [] MacroCircuitData.program MacroCircuitData.proposedTrace
    (by simpa using MacroRawBase.macro_jet_run)
  have hc := run_correct [] MacroCircuitData.program env (by simp) hr
  refine ⟨env,hr,hj,?_⟩
  apply MacroCircuitLift.facets_oriented env hc
  · rw [hj]
    exact MacroRawBase.macro_good
  · rw [hj]
    exact MacroAreaOrientation.macro_area_positive

theorem macro_facet_count (env : List Node) : (MacroCircuitLift.facets env).length=24 := by
  simp only [MacroCircuitLift.facets,List.length_map,List.length_zip,
    MacroCircuitLift.normals,List.length_map]
  rfl

/-- Complete macro-to-literal-history-to-computed-bound theorem. The only
history conditions concern its explicit finite indices and barycentric data.
Reliefs may be arbitrary and independent at every birth. -/
theorem macro_stellar_body (ss : List Step)
    (hi : indicesAccepted 24 ss=true)
    (hb : ∀ s, s∈ss → PositiveBirth s.birth) :
    ∃ env : List Node, ∃ out : List EFacet, ∃ cert : Certificate,
      run [] MacroCircuitData.program=some env ∧
      LiteralStellarHistory.history (MacroCircuitLift.facets env) ss=some out ∧
      out.length=24+2*ss.length ∧
      checkBody out=some cert ∧ SemanticBounds out cert := by
  obtain ⟨env,hm,hjets,hgood⟩ := macro_execution
  have hi' : indicesAccepted (MacroCircuitLift.facets env).length ss=true := by
    rw [macro_facet_count]
    exact hi
  obtain ⟨out,ho,hlen⟩ := history_exists (MacroCircuitLift.facets env) ss hi'
  obtain ⟨cert,hc,hsem⟩ := literal_history_certificate (MacroCircuitLift.facets env) ss out hgood hb ho
  rw [macro_facet_count] at hlen
  exact ⟨env,out,cert,hm,ho,hlen,hc,hsem⟩

end ConvexUnfolding.SectionC.MacroRawStellarConstruction
