module

public import ConvexUnfolding.Polyhedron.Seed.MacroCoverBlock50

/-! Copyright (c) 2026 Robert D. Barish.
Apache-2.0. Exact complete dependency-cover certificate for the actual fixed
macro, assembled from 51 independent kernel-normalized checks. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroDependencyLayout
open CircuitProgram MacroCircuitLift PointwiseEvaluation

theorem macro_dependency_cover :
    parentCover macroInputGraph MacroSeedSafety.outputRegisters macroParents=true := by
  change (List.range macroInputGraph.length).all macroParentRow=true
  rw [macro_graph_length,macro_cover_range]
  exact cover_prefix51

theorem macro_all_defined (u : Rat) (env : List Node)
    (hr : run [] MacroCircuitData.program=some env)
    (hd : KnownDefined u env MacroSeedSafety.outputRegisters) :
    ∀i, i<MacroCircuitData.program.length → DefinedAt u (expressionAt env i) :=
  run_parentCover_sound u MacroCircuitData.program env hr macroInputGraph
    MacroSeedSafety.outputRegisters macroParents macro_inputGraph.symm
    macro_dependency_cover hd

theorem macro_inverse_nonzero (u : Rat) (env : List Node)
    (hr : run [] MacroCircuitData.program=some env)
    (hd : KnownDefined u env MacroSeedSafety.outputRegisters)
    (i a : Nat) (hi : MacroCircuitData.program[i]?=some (.inverse a)) :
    value u (expressionAt env a)≠0 :=
  run_inverse_nonzero u MacroCircuitData.program env hr i a hi
    (macro_all_defined u env hr hd i (List.getElem?_eq_some_iff.mp hi).choose)

end ConvexUnfolding.SectionC.MacroDependencyLayout
