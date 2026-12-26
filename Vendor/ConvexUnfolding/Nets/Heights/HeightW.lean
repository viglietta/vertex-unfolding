module

public import ConvexUnfolding.Nets.Heights.CoeffHeight
public import ConvexUnfolding.Machines.SignedRationalField
public import ConvexUnfolding.Machines.RegisteredIteration
public import ConvexUnfolding.Machines.RegisteredSelection

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# `heightW`: the registered program computing the coefficient height

Module `ConvexUnfolding.Nets.Heights.HeightW`,
namespace `ConvexUnfolding.SectionI.Ext`.

`heightW x` is the little-endian binary word of `coeffHeight x = 528·|x| + 1413866`
(read with `BinaryArithmetic.value`). It is the registered iteration
`iterateWith addStep (constWord ⟦1413866⟧) id`: starting from the constant `1413866`,
it adds `528` once per input cell, with the inherited registered binary addition
`SignedRationalField.totalOf`. Nothing depends on parsing, exterior states or rows.

Proved, unconditionally and for **every** input word:
* `heightW_polyTime : PolyTime heightW` (iteration with additive state growth, `+11` cells per round);
* `heightW_value_all : value (heightW x) = coeffHeight x`, hence the design notes form
  `heightW_value` (on valid words).
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Ext

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionF.SignedRationalField (total totalOf totalOf_spec totalOf_polyTime
  total_value total_length)
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionI.Interface (W)

/-- Little-endian binary digits of `n`. -/
def hgtBits (n : Nat) : Word :=
  if h : n=0 then [] else (n%2==1) :: hgtBits (n/2)
termination_by n
decreasing_by omega

theorem hgtBits_value (n : Nat) : value (hgtBits n)=n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [hgtBits]
    by_cases h : n=0
    · simp [h,value]
    · simp only [h,↓reduceDIte,value,bit]
      have := ih (n/2) (by omega)
      rw [this]
      by_cases hb : n%2=1
      · simp [hb]; omega
      · have : n%2=0 := by omega
        simp [this]; omega

theorem hgtBits_528_length : (hgtBits 528).length=10 := by
  simp [hgtBits]

/-- One round: add `528`. -/
def addStep : Word → Word := totalOf (fun w => w) (constWord (hgtBits 528))

theorem addStep_value (a : Word) : value (addStep a)=value a+528 := by
  rw [addStep,totalOf_spec,total_value]
  simp [constWord,hgtBits_value]

theorem addStep_length (a : Word) : (addStep a).length≤a.length+11 := by
  rw [addStep,totalOf_spec]
  have := total_length a (hgtBits 528)
  simp only [constWord,hgtBits_528_length] at this ⊢
  omega

theorem addStep_polyTime : PolyTime addStep :=
  totalOf_polyTime _ _ polyTime_id (constWord_polyTime _)

theorem iter_addStep_value (n : Nat) (a : Word) : value (iter addStep n a)=value a+528*n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih => rw [iter_succ,ih,addStep_value]; rw [Nat.mul_succ]; omega

/-- **`Ext.heightW`**. -/
def heightW : W → W := iterateWith addStep (constWord (hgtBits 1413866)) (fun w => w)

theorem heightW_polyTime : PolyTime heightW :=
  iterateWith_polyTime _ _ _ (iterateWord_polyTime_of_additive addStep addStep_polyTime 11 addStep_length)
    (constWord_polyTime _) polyTime_id

theorem heightW_value_all (x : W) : value (heightW x)=coeffHeight x := by
  rw [heightW,iterateWith,iter_addStep_value,coeffHeight_eq]
  simp only [constWord,hgtBits_value]
  omega

/-- The design notes `heightW_value`. -/
theorem heightW_value : ∀ x src, BinarySource.parse x=some src →
    value (heightW x)=coeffHeight x :=
  fun x _ _ => heightW_value_all x

end ConvexUnfolding.SectionI.Ext
