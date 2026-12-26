module

public import ConvexUnfolding.Machines.RationalParserArithmetic
public import ConvexUnfolding.Machines.SupportingPlaneProgram

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

From three consecutive original rational prefixes to one internal point.
The program runs the parser adapter three times, each time on the
exact suffix left by the previous run, combines the three success tags with
the registered Boolean graph and returns the point together with the final
unconsumed suffix. On three successful original parses the point represents
the three original numeric values; if any parse fails the tag is false.

This converts one vertex prefix. It is not the loop over the complete CUN
vertex and face streams.
-/

@[expose] public section
namespace ConvexUnfolding.SectionF.ParsedPointProgram

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionE.SignedRationalNormalization (encode signedValue)
open ConvexUnfolding.SectionE.RationalParserArithmetic
open ConvexUnfolding.SectionF.SupportingPlaneProgram

def tagOf (r : Complexity.Word) := firstWord r
def scalarOf (r : Complexity.Word) := firstWord (secondWord r)
def suffixOf (r : Complexity.Word) := secondWord (secondWord r)

def record1 (bits : Complexity.Word) := arithmeticRecordWord bits
def record2 (bits : Complexity.Word) := arithmeticRecordWord (suffixOf (record1 bits))
def record3 (bits : Complexity.Word) := arithmeticRecordWord (suffixOf (record2 bits))

theorem tagOf_polyTime : PolyTime tagOf := firstWord_polyTime
theorem scalarOf_polyTime : PolyTime scalarOf := firstWord_polyTime.comp secondWord_polyTime
theorem suffixOf_polyTime : PolyTime suffixOf := secondWord_polyTime.comp secondWord_polyTime
theorem record1_polyTime : PolyTime record1 := arithmeticRecordWord_polyTime
theorem record2_polyTime : PolyTime record2 :=
  polyTime_comp (g:=arithmeticRecordWord) arithmeticRecordWord_polyTime
    (polyTime_comp (g:=suffixOf) suffixOf_polyTime record1_polyTime)
theorem record3_polyTime : PolyTime record3 :=
  polyTime_comp (g:=arithmeticRecordWord) arithmeticRecordWord_polyTime
    (polyTime_comp (g:=suffixOf) suffixOf_polyTime record2_polyTime)

def pointWord : Complexity.Word → Complexity.Word :=
  pairWith (fun b => scalarOf (record1 b))
    (pairWith (fun b => scalarOf (record2 b)) (fun b => scalarOf (record3 b)))
def pointTag : Complexity.Word → Complexity.Word :=
  combine (· && ·) (fun b => tagOf (record1 b))
    (combine (· && ·) (fun b => tagOf (record2 b)) (fun b => tagOf (record3 b)))
def pointSuffix (bits : Complexity.Word) := suffixOf (record3 bits)
def pointRecordWord : Complexity.Word → Complexity.Word :=
  pairWith pointTag (pairWith pointWord pointSuffix)

theorem pointWord_polyTime : PolyTime pointWord :=
  pairWith_polyTime _ _ (polyTime_comp (g:=scalarOf) scalarOf_polyTime record1_polyTime)
    (pairWith_polyTime _ _ (polyTime_comp (g:=scalarOf) scalarOf_polyTime record2_polyTime)
      (polyTime_comp (g:=scalarOf) scalarOf_polyTime record3_polyTime))
theorem pointTag_polyTime : PolyTime pointTag :=
  combine_polyTime _ _ _ (polyTime_comp (g:=tagOf) tagOf_polyTime record1_polyTime)
    (combine_polyTime _ _ _ (polyTime_comp (g:=tagOf) tagOf_polyTime record2_polyTime)
      (polyTime_comp (g:=tagOf) tagOf_polyTime record3_polyTime))
theorem pointSuffix_polyTime : PolyTime pointSuffix :=
  polyTime_comp (g:=suffixOf) suffixOf_polyTime record3_polyTime
theorem pointRecordWord_polyTime : PolyTime pointRecordWord :=
  pairWith_polyTime _ _ pointTag_polyTime
    (pairWith_polyTime _ _ pointWord_polyTime pointSuffix_polyTime)

/-- One successful original prefix parse yields a represented scalar. -/
theorem scalar_represents (q : BinaryRational.Code) :
    Represents (encode q.negative q.numerator (denominatorField q)) q.numeric.value :=
  ⟨q.negative,q.numerator,denominatorField q,rfl,denominatorField_positive q,
    scalar_numeric_value q⟩

/-- Three successful consecutive original parses: true tag, the represented
point of the three original numeric values, and the exact final suffix. -/
theorem pointRecordWord_success (bits : Complexity.Word) (q1 q2 q3 : BinaryRational.Code)
    (t1 t2 t3 : Complexity.Word)
    (h1 : BinaryRational.parse bits=some (q1,t1))
    (h2 : BinaryRational.parse t1=some (q2,t2))
    (h3 : BinaryRational.parse t2=some (q3,t3)) :
    pointRecordWord bits=pairWords [true] (pairWords (pointWord bits) t3) ∧
      RepresentsPoint (pointWord bits)
        ⟨q1.numeric.value,q2.numeric.value,q3.numeric.value⟩ := by
  have e1 : record1 bits=
      pairWords [true] (pairWords (encode q1.negative q1.numerator (denominatorField q1)) t1) :=
    arithmeticRecordWord_success bits q1 t1 h1
  have e2 : record2 bits=
      pairWords [true] (pairWords (encode q2.negative q2.numerator (denominatorField q2)) t2) := by
    rw [record2,e1]
    simpa [suffixOf] using arithmeticRecordWord_success t1 q2 t2 h2
  have e3 : record3 bits=
      pairWords [true] (pairWords (encode q3.negative q3.numerator (denominatorField q3)) t3) := by
    rw [record3,e2]
    simpa [suffixOf] using arithmeticRecordWord_success t2 q3 t3 h3
  constructor
  · simp [pointRecordWord,pairWith,pointTag,pointSuffix,combine_spec,tagOf,suffixOf,e1,e2,e3]
  · simp only [RepresentsPoint,pointWord,pairWith,firstWord_pair,secondWord_pair,scalarOf,e1,e2,e3]
    exact ⟨scalar_represents q1,scalar_represents q2,scalar_represents q3⟩

/-- The tag is the conjunction of the three original parser successes on
the three actually threaded inputs, on every word. -/
theorem pointTag_spec (bits : Complexity.Word) :
    pointTag bits=[(BinaryRational.parse bits).isSome &&
      ((BinaryRational.parse (suffixOf (record1 bits))).isSome &&
        (BinaryRational.parse (suffixOf (record2 bits))).isSome)] := by
  simp [pointTag,combine_spec,tagOf,record1,record2,record3,arithmeticRecordWord_tag]

end ConvexUnfolding.SectionF.ParsedPointProgram
