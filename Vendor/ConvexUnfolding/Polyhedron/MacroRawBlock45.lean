module

public import ConvexUnfolding.Polyhedron.MacroRawData
public import ConvexUnfolding.Polyhedron.Seed.MacroRawFast

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Kernel-checked integer arithmetic for literal macro block 45. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroRawBlock45
open ConvexUnfolding.SectionC.RawCircuitTrace
open ConvexUnfolding.SectionC.CircuitProgram
open ConvexUnfolding.SectionC.MacroCircuitData
open ConvexUnfolding.SectionC.MacroRawData
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem raw_split : rawAll = rawPrefix45 ++ rawBlock45 ++ (rawBlock46 ++ rawBlock47 ++ rawBlock48 ++ rawBlock49 ++ rawBlock50) := by
  simp only [rawAll, rawPrefix46, rawPrefix47, rawPrefix48, rawPrefix49, rawPrefix50, rawPrefix51, List.append_assoc]

theorem block_checked : checkRawTrace rawPrefix45 programBlock45 rawBlock45=true := by
  rw [← checkRawTraceT_eq _ _ _ _ raw_split]
  simp only [rawPrefix45, rawPrefix44, rawPrefix43, rawPrefix42, rawPrefix41, rawPrefix40, rawPrefix39, rawPrefix38, rawPrefix37, rawPrefix36, rawPrefix35, rawPrefix34, rawPrefix33, rawPrefix32, rawPrefix31, rawPrefix30, rawPrefix29, rawPrefix28, rawPrefix27, rawPrefix26, rawPrefix25, rawPrefix24, rawPrefix23, rawPrefix22, rawPrefix21, rawPrefix20, rawPrefix19, rawPrefix18, rawPrefix17, rawPrefix16, rawPrefix15, rawPrefix14, rawPrefix13, rawPrefix12, rawPrefix11, rawPrefix10, rawPrefix9, rawPrefix8, rawPrefix7, rawPrefix6, rawPrefix5, rawPrefix4, rawPrefix3, rawPrefix2, rawPrefix1, rawPrefix0, List.length_append, List.length_nil]
  decide +kernel

theorem prefix_valid_checked :
    rawPrefix45.all (fun j => decide (j.base.den≠0 ∧ j.deriv.den≠0))=true :=
  prefix_valid_of _ _ (by rw [raw_split, List.append_assoc])

theorem block_run : jetRun tracePrefix45 programBlock45=some tracePrefix46 := by
  have hv : ∀ j, j∈rawPrefix45 → j.Valid := by
    intro j hj
    change j.base.den≠0 ∧ j.deriv.den≠0
    exact _root_.of_decide_eq_true ((List.all_eq_true.mp prefix_valid_checked) j hj)
  have h := rawTrace_sound rawPrefix45 programBlock45 rawBlock45 hv block_checked
  rw [rawPrefix_value45,List.map_append,rawPrefix_value45,rawBlock_value45] at h
  exact h

end ConvexUnfolding.SectionC.MacroRawBlock45
