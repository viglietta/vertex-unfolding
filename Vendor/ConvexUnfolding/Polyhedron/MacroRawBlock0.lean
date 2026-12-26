module

public import ConvexUnfolding.Polyhedron.MacroRawData
public import ConvexUnfolding.Polyhedron.Seed.MacroRawFast

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Kernel-checked integer arithmetic for literal macro block 0. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroRawBlock0
open ConvexUnfolding.SectionC.RawCircuitTrace
open ConvexUnfolding.SectionC.CircuitProgram
open ConvexUnfolding.SectionC.MacroCircuitData
open ConvexUnfolding.SectionC.MacroRawData
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem raw_split : rawAll = rawPrefix0 ++ rawBlock0 ++ (rawBlock1 ++ rawBlock2 ++ rawBlock3 ++ rawBlock4 ++ rawBlock5 ++ rawBlock6 ++ rawBlock7 ++ rawBlock8 ++ rawBlock9 ++ rawBlock10 ++ rawBlock11 ++ rawBlock12 ++ rawBlock13 ++ rawBlock14 ++ rawBlock15 ++ rawBlock16 ++ rawBlock17 ++ rawBlock18 ++ rawBlock19 ++ rawBlock20 ++ rawBlock21 ++ rawBlock22 ++ rawBlock23 ++ rawBlock24 ++ rawBlock25 ++ rawBlock26 ++ rawBlock27 ++ rawBlock28 ++ rawBlock29 ++ rawBlock30 ++ rawBlock31 ++ rawBlock32 ++ rawBlock33 ++ rawBlock34 ++ rawBlock35 ++ rawBlock36 ++ rawBlock37 ++ rawBlock38 ++ rawBlock39 ++ rawBlock40 ++ rawBlock41 ++ rawBlock42 ++ rawBlock43 ++ rawBlock44 ++ rawBlock45 ++ rawBlock46 ++ rawBlock47 ++ rawBlock48 ++ rawBlock49 ++ rawBlock50) := by
  simp only [rawAll, rawPrefix1, rawPrefix2, rawPrefix3, rawPrefix4, rawPrefix5, rawPrefix6, rawPrefix7, rawPrefix8, rawPrefix9, rawPrefix10, rawPrefix11, rawPrefix12, rawPrefix13, rawPrefix14, rawPrefix15, rawPrefix16, rawPrefix17, rawPrefix18, rawPrefix19, rawPrefix20, rawPrefix21, rawPrefix22, rawPrefix23, rawPrefix24, rawPrefix25, rawPrefix26, rawPrefix27, rawPrefix28, rawPrefix29, rawPrefix30, rawPrefix31, rawPrefix32, rawPrefix33, rawPrefix34, rawPrefix35, rawPrefix36, rawPrefix37, rawPrefix38, rawPrefix39, rawPrefix40, rawPrefix41, rawPrefix42, rawPrefix43, rawPrefix44, rawPrefix45, rawPrefix46, rawPrefix47, rawPrefix48, rawPrefix49, rawPrefix50, rawPrefix51, List.append_assoc]

theorem block_checked : checkRawTrace rawPrefix0 programBlock0 rawBlock0=true := by
  rw [← checkRawTraceT_eq _ _ _ _ raw_split]
  simp only [rawPrefix0, List.length_append, List.length_nil]
  decide +kernel

theorem prefix_valid_checked :
    rawPrefix0.all (fun j => decide (j.base.den≠0 ∧ j.deriv.den≠0))=true :=
  prefix_valid_of _ _ (by rw [raw_split, List.append_assoc])

theorem block_run : jetRun tracePrefix0 programBlock0=some tracePrefix1 := by
  have hv : ∀ j, j∈rawPrefix0 → j.Valid := by
    intro j hj
    change j.base.den≠0 ∧ j.deriv.den≠0
    exact _root_.of_decide_eq_true ((List.all_eq_true.mp prefix_valid_checked) j hj)
  have h := rawTrace_sound rawPrefix0 programBlock0 rawBlock0 hv block_checked
  rw [rawPrefix_value0,List.map_append,rawPrefix_value0,rawBlock_value0] at h
  exact h

end ConvexUnfolding.SectionC.MacroRawBlock0
