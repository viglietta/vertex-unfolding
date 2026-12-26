module

public import ConvexUnfolding.Nets.Registered.SourceData

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Specifications of the REG3 inputs of `constructW`

Module `ConvexUnfolding.Nets.Registered.SourceInterface`. Companion: the design notes §5.

Data-free specifications (Props) of the two REG3 programs that `constructW` consumes besides
`targetW` (`TargetSpec`, `ConvexUnfolding.Nets.Registered.SourceData`) and `labelsW` (`LabelsSpec`,
`ConvexUnfolding.Nets.Registered.CoreAssembly`):

* `WeightsSpec weightsW`: the padded weights `srcWeights x` (Interface) as an encoded list of
  binary words, on valid words;
* `ReliefWSpec reliefW`: on input `pairWords x (1^(H x))`, the encoded list of the
  `FixedGuardData.plan.length` relief values `Con.relief (srcN x) (srcT x) ξ k`, `k < plan.length`,
  with `ξ = 1/power (reliefExponent (H x))` (the values used by `fixedOperations`), as rational words.

Nothing is proved here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open ConvexUnfolding.SectionF.SupportingPlaneProgram (Represents)

/-- Registered padded weights (REG3, item 1). -/
def WeightsSpec (weightsW : W → W) : Prop :=
  ∀x src, BinarySource.parse x=some src →
    ∃ws : List W, weightsW x=encodeList ws ∧ ListRel (fun w n => value w=n) ws (srcWeights x)

/-- Registered relief values of every planned birth (REG3, item 2). -/
def ReliefWSpec (reliefW : W → W) (H : W → Nat) : Prop :=
  ∀x src, BinarySource.parse x=some src →
    ∃rws : List W, reliefW (pairWords x (List.replicate (H x) true))=encodeList rws ∧
      ListRel Represents rws ((List.range SectionC.FixedGuardData.plan.length).map
        (Con.relief (srcN x) (srcT x)
          (1/SectionC.DyadicBounds.power (SectionB.FiniteSchedule.reliefExponent (H x)))))

end ConvexUnfolding.SectionI.Reg
