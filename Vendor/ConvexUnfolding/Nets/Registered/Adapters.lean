module

public import ConvexUnfolding.Nets.Registered.Labels
public import ConvexUnfolding.Nets.Registered.Relief
public import ConvexUnfolding.Nets.Registered.TruthRows
public import ConvexUnfolding.Nets.Registered.Compile
public import ConvexUnfolding.Nets.Registered.CoreAssembly2

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# REG3 pieces in the form consumed by REG's revised assembly

Module `ConvexUnfolding.Nets.Registered.Adapters`.

REG's revised assembly `ConvexUnfolding.Nets.Registered.CoreAssembly2` replaced the unsatisfiable binary `LabelsSpec`
by `Reg.LabelsSpecU` (unary `N` given as `List.replicate n true`). This module states the REG3
deliverables in REG's binding names:

* `labelsW_specU : Reg.LabelsSpecU labelsW` (from `labelsW_spec`, which holds for every word);
* `reg3_pieces`: `TargetSpec targetW`, `NTSpec ntW`, `LabelsSpecU labelsW`,
  `∀ H, ReliefWSpec reliefW H`, and `PolyTime` of `targetW`, `ntW`, `labelsW`, `reliefW`.

* `reg3_weights_from_cnf`: for every program `cnfW` with `CnfSpec cnfW` and `PolyTime cnfW`,
  `weightsWOf (truthWOf cnfW)` satisfies `Reg.WeightsSpec` and `PolyTime`;
* **`weightsW := weightsWOf (truthWOf cnfW)`** with the registered compiled CNF of
  `ConvexUnfolding.Nets.Registered.Compile`: `weightsW_spec : Reg.WeightsSpec weightsW`, `weightsW_polyTime`
  (unconditional);
* `reg3_all`: all four REG3 programs with their specifications and `PolyTime`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg3

open Complexity

theorem labelsW_specU : Reg.LabelsSpecU labelsW := by
  intro n
  have h := labelsW_spec (List.replicate n true)
  rw [List.length_replicate] at h
  exact h

/-- Everything REG3 delivers, in REG's binding names. -/
theorem reg3_pieces :
    Reg.TargetSpec targetW ∧ PolyTime targetW ∧ Reg.NTSpec ntW ∧ PolyTime ntW ∧
      Reg.LabelsSpecU labelsW ∧ PolyTime labelsW ∧
      (∀H : Word → Nat, Reg.ReliefWSpec reliefW H) ∧ PolyTime reliefW :=
  ⟨targetW_spec,targetW_polyTime,ntW_spec,ntW_polyTime,labelsW_specU,labelsW_polyTime,reliefW_spec,
    reliefW_polyTime⟩

/-- The padded weights, conditional only on a registered compiled CNF. -/
theorem reg3_weights_from_cnf (cnfW : Word → Word) (h : CnfSpec cnfW) (hp : PolyTime cnfW) :
    Reg.WeightsSpec (weightsWOf (truthWOf cnfW)) ∧ PolyTime (weightsWOf (truthWOf cnfW)) :=
  weightsW_of_cnf cnfW h hp

/-- **The registered padded weights.** -/
def weightsW : Word → Word := weightsWOf (truthWOf cnfW)

theorem weightsW_spec : Reg.WeightsSpec weightsW := (weightsW_of_cnf cnfW cnfW_spec cnfW_polyTime).1
theorem weightsW_polyTime : PolyTime weightsW := (weightsW_of_cnf cnfW cnfW_spec cnfW_polyTime).2

/-- Everything REG3 delivers, including the padded weights, in REG's binding names. -/
theorem reg3_all :
    Reg.TargetSpec targetW ∧ PolyTime targetW ∧ Reg.NTSpec ntW ∧ PolyTime ntW ∧
      Reg.LabelsSpecU labelsW ∧ PolyTime labelsW ∧
      (∀H : Word → Nat, Reg.ReliefWSpec reliefW H) ∧ PolyTime reliefW ∧
      Reg.WeightsSpec weightsW ∧ PolyTime weightsW :=
  ⟨targetW_spec,targetW_polyTime,ntW_spec,ntW_polyTime,labelsW_specU,labelsW_polyTime,reliefW_spec,
    reliefW_polyTime,weightsW_spec,weightsW_polyTime⟩

end ConvexUnfolding.SectionI.Reg3
