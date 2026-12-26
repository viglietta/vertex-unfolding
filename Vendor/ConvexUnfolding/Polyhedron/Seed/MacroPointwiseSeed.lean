module

public import ConvexUnfolding.Polyhedron.Seed.MacroUpperGeometry
public import ConvexUnfolding.Polyhedron.Seed.MacroSeedReflection
public import ConvexUnfolding.Polyhedron.Seed.MacroSeedEvaluation

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Full ordinary-parameter unit normals and plane incidence for all twenty-four
actual fixed macro facets. Inverse safety and nonzero vertical normals follow
from the actual completed history's checked certificate; seed geometry is a
conclusion, never a premise or a supplied correctness field. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroPointwiseSeed
open CircuitProgram CircuitPattern MacroPrimitiveData MacroSeedFacets
  MacroUpperPoints MacroUpperGeometry MacroSeedReflection MacroSeedEvaluation
  LiteralStellarBirth LiteralStellarHistory LiteralBodyCertificate AnalyticCircuit
open StellarHistoryJet (Step)

/-- Structural algebra plus the literal primitive checks covers both halves
of the actual macro, including the unchanged lower orientation. -/
theorem macro_plane_geometry (s : Rat) (V : Nat → Rat)
    (hL : Layout MacroCircuitData.program (s*s) V) (hR : Regular V) :
    ∀ f, f∈upperFacets V++lowerFacets V → PlaneGood s f := by
  have h := upper_geometry s V hL hR
  have hl := lower_good s (s*s) V hL h.2.1 h.2.2.1 h.2.2.2.1
    h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2 h.1
  intro f hf
  rcases List.mem_append.mp hf with hu | hd
  · exact h.1 f hu
  · exact hl f hd

/-- The fixed macro's previously explicit pointwise seed invariant is derived
on the very same domain computed for the actual completed literal history.
The initial jet invariant is not substituted for ordinary-parameter geometry. -/
theorem checked_macro_seed_good (s : Rat) (env : List Node) (ss : List Step)
    (out : List EFacet) (cert : Certificate)
    (hr : run [] MacroCircuitData.program=some env)
    (ho : history (MacroCircuitLift.facets env) ss=some out)
    (hc : checkBody out=some cert) (hu : InDomain cert.domain (s*s)) :
    ∀ f, f∈MacroCircuitLift.facets env → PointwiseStellarAlgebra.Good s (f.value (s*s)) := by
  have he := checked_macro_seed_evaluation env ss out cert hr ho hc (s*s) hu
  have hg := macro_plane_geometry s (values (s*s) env) he.1 he.2.1
  intro f hf
  have hm : f.value (s*s)∈(MacroCircuitLift.facets env).map (fun f => f.value (s*s)) :=
    List.mem_map.mpr ⟨f,hf,rfl⟩
  rewrite [actual_facets_values] at hm
  have hp := hg (f.value (s*s)) hm
  exact ⟨hp.1,hp.2.1,hp.2.2,he.2.2 f hf⟩

end ConvexUnfolding.SectionC.MacroPointwiseSeed
