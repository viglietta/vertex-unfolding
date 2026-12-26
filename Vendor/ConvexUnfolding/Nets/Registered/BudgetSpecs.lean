module

public import ConvexUnfolding.Nets.Registered.CoreAssembly2
public import ConvexUnfolding.Nets.Registered.SSAEval

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# REG4 deliverables: `PointsValSpec'` and `RecordsValSpec'` (budgeted evaluators)

Module `ConvexUnfolding.Nets.Registered.BudgetSpecs`, namespace `ConvexUnfolding.SectionI.Reg4`.

The binding statements are REG's `Reg.PointsValSpec'` and `Reg.RecordsValSpec'` (module
`ConvexUnfolding.Nets.Registered.CoreAssembly2`, verbatim, unchanged): input `pairWords B (pairWords cw (pairWords sw L))`,
meaning required when `CircuitsRep cw nodes fs`, `Represents sw s`, `ratSize s ≤ |B|` and
`NodesFit B nodes (s*s)` (every register value at `u = s*s` has `ratSize ≤ |B|`).

Proved:
* `pointsValW_spec : Reg.PointsValSpec' pointsValW` and `pointsValW_polyTime : PolyTime pointsValW`;
* `recordsValW_spec : SortLabelWSpec sortLabelW → Reg.RecordsValSpec' (recordsValW sortLabelW)` and
  `recordsValW_polyTime : PolyTime sortLabelW → PolyTime (recordsValW sortLabelW)`;
* `reg4_pieces`: both together, in the form consumed by `CorePieces.AllSpecs'`/`AllPolyTime`.

All `PolyTime` statements are the unchanged `Complexity.PolyTime` on **every** input word (the
register loop runs under `budgetedW`). The hypothesis `ratSize s ≤ |B|` of the binding specs is
not needed by this implementation. -/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg4

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionI.Reg
open ConvexUnfolding.SectionC.CircuitProgram (Node)

theorem valOf_length_le (u : Rat) (n : Node) :
    (valOf u n).length≤2*ratSize (SectionC.PointwiseEvaluation.value u n.expression)+4 := by
  rw [valOf,ratWord_length,ratSize]
  omega

theorem fit_of_nodesFit {B : W} {nodes : List Node} {u : Rat} (h : NodesFit B nodes u) :
    ∀n, n∈nodes → (valOf u n).length≤2*B.length+4 := by
  intro n hn
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hn
  have h1 := h i n hi
  have h2 := valOf_length_le u n
  omega

/-- **REG4 deliverable 1**: the budgeted point evaluator meets REG's `PointsValSpec'`. -/
theorem pointsValW_spec : PointsValSpec' pointsValW := by
  intro B cw nodes fs sw s pws es hc hs _ hfit hp
  exact pointsValW_eval B cw sw nodes fs s pws es hc hs (fit_of_nodesFit hfit) hp

/-- **REG4 deliverable 2**: the budgeted record evaluator meets REG's `RecordsValSpec'`, given
REG2's `SortLabelWSpec`. -/
theorem recordsValW_spec (sortLabelW : W → W) (hsl : SortLabelWSpec sortLabelW) :
    RecordsValSpec' (recordsValW sortLabelW) := by
  intro B cw nodes fs sw s lws qs hc hs _ hfit hl
  exact recordsValW_eval sortLabelW hsl B cw sw nodes fs s lws qs hc hs (fit_of_nodesFit hfit) hl

/-- Both REG4 pieces, specifications and all-input polynomial time. -/
theorem reg4_pieces (sortLabelW : W → W) (hsl : SortLabelWSpec sortLabelW) (hp : PolyTime sortLabelW) :
    PointsValSpec' pointsValW ∧ RecordsValSpec' (recordsValW sortLabelW) ∧
      PolyTime pointsValW ∧ PolyTime (recordsValW sortLabelW) :=
  ⟨pointsValW_spec,recordsValW_spec sortLabelW hsl,pointsValW_polyTime,recordsValW_polyTime sortLabelW hp⟩

end ConvexUnfolding.SectionI.Reg4
