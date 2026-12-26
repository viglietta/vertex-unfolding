module

public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows0
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows1
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows2
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows3
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows4
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows5
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows6
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows7
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows8
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows9
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows10
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows11
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows12
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows13
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows14
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows15
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows16
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows17
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows18
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows19
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows20
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows21
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows22
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows23
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows24
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows25
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows26
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows27
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows28
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows29
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows30
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows31
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows32
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows33
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows34
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows35
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows36
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows37
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows38
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows39
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows40
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows41
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows42
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows43
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows44
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows45
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows46
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows47
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows48
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows49
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows50
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows51
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows52
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows53
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows54
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows55
public import ConvexUnfolding.Polyhedron.Generator.ReferenceRows56

/-! Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
Composition of all 57 bounded kernel checks; exact inverse equations prove the
face-index bijection and exact corner equations prove every cyclic rotation. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.ReferenceOrderChecks
open HistoryPlan CyclicHistory ReferenceOrderData FixedGuardData
set_option maxRecDepth 20000

theorem range_partition : List.range 1798=
  (List.range' 0 32)++
  (List.range' 32 32)++
  (List.range' 64 32)++
  (List.range' 96 32)++
  (List.range' 128 32)++
  (List.range' 160 32)++
  (List.range' 192 32)++
  (List.range' 224 32)++
  (List.range' 256 32)++
  (List.range' 288 32)++
  (List.range' 320 32)++
  (List.range' 352 32)++
  (List.range' 384 32)++
  (List.range' 416 32)++
  (List.range' 448 32)++
  (List.range' 480 32)++
  (List.range' 512 32)++
  (List.range' 544 32)++
  (List.range' 576 32)++
  (List.range' 608 32)++
  (List.range' 640 32)++
  (List.range' 672 32)++
  (List.range' 704 32)++
  (List.range' 736 32)++
  (List.range' 768 32)++
  (List.range' 800 32)++
  (List.range' 832 32)++
  (List.range' 864 32)++
  (List.range' 896 32)++
  (List.range' 928 32)++
  (List.range' 960 32)++
  (List.range' 992 32)++
  (List.range' 1024 32)++
  (List.range' 1056 32)++
  (List.range' 1088 32)++
  (List.range' 1120 32)++
  (List.range' 1152 32)++
  (List.range' 1184 32)++
  (List.range' 1216 32)++
  (List.range' 1248 32)++
  (List.range' 1280 32)++
  (List.range' 1312 32)++
  (List.range' 1344 32)++
  (List.range' 1376 32)++
  (List.range' 1408 32)++
  (List.range' 1440 32)++
  (List.range' 1472 32)++
  (List.range' 1504 32)++
  (List.range' 1536 32)++
  (List.range' 1568 32)++
  (List.range' 1600 32)++
  (List.range' 1632 32)++
  (List.range' 1664 32)++
  (List.range' 1696 32)++
  (List.range' 1728 32)++
  (List.range' 1760 32)++
  (List.range' 1792 6) := by decide +kernel

theorem all_rows_checked : (List.range 1798).all rowValid=true := by
  rw [range_partition]
  simp only [List.all_append,reference_rows_0,reference_rows_1,reference_rows_2,reference_rows_3,reference_rows_4,reference_rows_5,reference_rows_6,reference_rows_7,reference_rows_8,reference_rows_9,reference_rows_10,reference_rows_11,reference_rows_12,reference_rows_13,reference_rows_14,reference_rows_15,reference_rows_16,reference_rows_17,reference_rows_18,reference_rows_19,reference_rows_20,reference_rows_21,reference_rows_22,reference_rows_23,reference_rows_24,reference_rows_25,reference_rows_26,reference_rows_27,reference_rows_28,reference_rows_29,reference_rows_30,reference_rows_31,reference_rows_32,reference_rows_33,reference_rows_34,reference_rows_35,reference_rows_36,reference_rows_37,reference_rows_38,reference_rows_39,reference_rows_40,reference_rows_41,reference_rows_42,reference_rows_43,reference_rows_44,reference_rows_45,reference_rows_46,reference_rows_47,reference_rows_48,reference_rows_49,reference_rows_50,reference_rows_51,reference_rows_52,reference_rows_53,reference_rows_54,reference_rows_55,reference_rows_56,Bool.true_and]

theorem row_valid (i : Nat) (hi : i<1798) :
    (rowAt i).1<1798 ∧ inverseAt i<1798 ∧
    (rowAt (inverseAt i)).1=i ∧ inverseAt (rowAt i).1=i ∧
    referenceAt i=rotateLabels (rowAt i).2 (terminalAt (rowAt i).1) :=
  of_decide_eq_true (List.all_eq_true.mp all_rows_checked i (List.mem_range.mpr hi))

def forward (i : Fin 1798) : Fin 1798 := ⟨(rowAt i.val).1,(row_valid i.val i.isLt).1⟩
def backward (i : Fin 1798) : Fin 1798 := ⟨inverseAt i.val,(row_valid i.val i.isLt).2.1⟩

theorem forward_backward (i : Fin 1798) : forward (backward i)=i :=
  Fin.ext (row_valid i.val i.isLt).2.2.1

theorem backward_forward (i : Fin 1798) : backward (forward i)=i :=
  Fin.ext (row_valid i.val i.isLt).2.2.2.1

theorem forward_injective : Function.Injective forward := by
  intro i j h
  have hh := congrArg backward h
  simpa only [backward_forward] using hh

theorem forward_surjective : Function.Surjective forward := fun i => ⟨backward i,forward_backward i⟩

end ConvexUnfolding.SectionC.ReferenceOrderChecks
