module

public import ConvexUnfolding.Polyhedron.Seed.MacroPointwiseSeed

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
History-independent use of the fixed macro's full ordinary geometry. A literal
constructor with cyclic parent reordering may derive these arithmetic seed
safety facts backward from its own final certificate and reuse the same proved
macro geometry without identifying its arithmetic output with another history. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroSeedInputSafety
open CircuitProgram MacroCircuitLift MacroDependencyLayout MacroSeedSafety
  MacroSeedEvaluation MacroPointwiseSeed MacroSeedFacets MacroUpperPoints
  PointwiseEvaluation

/-- Successful actual macro execution and arithmetic safety of its actual seed
expressions imply their full geometric invariant. The hypotheses express only
ordinary partial evaluation and nonzero vertical normal components, not unit
length, plane incidence, or an unproved geometry-correctness certificate. -/
theorem macro_seed_good_from_safety (s : Rat) (env : List Node)
    (hr : run [] MacroCircuitData.program=some env)
    (hd : ∀ f, f∈facets env → f.DefinedAt (s*s))
    (hz : ∀ f, f∈facets env → value (s*s) f.normal.z≠0) :
    ∀ f, f∈facets env → PointwiseStellarAlgebra.Good s (f.value (s*s)) := by
  have hroots := macro_roots_defined (s*s) env hd
  have hL := run_pattern_layout (s*s) MacroCircuitData.program env hr
  have hR : Regular (values (s*s) env) := by
    intro i a hi
    exact macro_inverse_nonzero (s*s) env hr hroots i a hi
  have hg := macro_plane_geometry s (values (s*s) env) hL hR
  intro f hf
  have hm : f.value (s*s)∈(facets env).map (fun f => f.value (s*s)) :=
    List.mem_map.mpr ⟨f,hf,rfl⟩
  rewrite [actual_facets_values] at hm
  have hp := hg (f.value (s*s)) hm
  exact ⟨hp.1,hp.2.1,hp.2.2,hz f hf⟩

end ConvexUnfolding.SectionC.MacroSeedInputSafety
