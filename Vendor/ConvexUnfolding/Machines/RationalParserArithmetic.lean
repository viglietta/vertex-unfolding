module

public import ConvexUnfolding.Machines.RegisteredWordViews
public import ConvexUnfolding.Machines.SignedRationalNormalization
public import ConvexUnfolding.Machines.RegisteredRationalOutput

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

The actual completed rational parser feeds the signed arithmetic encoding.
This adapter preserves its success tag and exact suffix, and executes the
binary increment from denominator-minus-one to the actual denominator.
It composes the inherited parser; it does not replace or re-prove syntax.
-/

@[expose] public section
namespace ConvexUnfolding.SectionE.RationalParserArithmetic

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open RegisteredPairMaps RegisteredWordViews
open SignedRationalNormalization (encode signedValue)

def fieldsWord (w : Word) := tailWord (tailWord w)
def signWord (w : Word) := headWord (tailWord w)
def numeratorWord (w : Word) := firstWord (fieldsWord w)
def denominatorMinusOneWord (w : Word) := firstWord (secondWord (fieldsWord w))
def suffixWord (w : Word) := secondWord (secondWord (fieldsWord w))
def denominatorWord (w : Word) := trim (addWord (pairWith denominatorMinusOneWord oneWord w))
def scalarWord := pairWith signWord (pairWith numeratorWord denominatorWord)
def adaptWord := pairWith headWord (pairWith scalarWord suffixWord)
def arithmeticRecordWord (bits : Word) := adaptWord (BinaryRational.rationalWord bits)

theorem fieldsWord_polyTime : PolyTime fieldsWord := tailWord_polyTime.comp tailWord_polyTime
theorem signWord_polyTime : PolyTime signWord := headWord_polyTime.comp tailWord_polyTime
theorem numeratorWord_polyTime : PolyTime numeratorWord := firstWord_polyTime.comp fieldsWord_polyTime
theorem denominatorMinusOneWord_polyTime : PolyTime denominatorMinusOneWord :=
  firstWord_polyTime.comp (secondWord_polyTime.comp fieldsWord_polyTime)
theorem suffixWord_polyTime : PolyTime suffixWord :=
  secondWord_polyTime.comp (secondWord_polyTime.comp fieldsWord_polyTime)
theorem denominatorWord_polyTime : PolyTime denominatorWord :=
  trim_polyTime.comp (addWord_polyTime.comp (pairWith_polyTime denominatorMinusOneWord oneWord
    denominatorMinusOneWord_polyTime oneWord_polyTime))
theorem scalarWord_polyTime : PolyTime scalarWord :=
  pairWith_polyTime _ _ signWord_polyTime
    (pairWith_polyTime _ _ numeratorWord_polyTime denominatorWord_polyTime)
theorem adaptWord_polyTime : PolyTime adaptWord :=
  pairWith_polyTime _ _ headWord_polyTime (pairWith_polyTime _ _ scalarWord_polyTime suffixWord_polyTime)
theorem arithmeticRecordWord_polyTime : PolyTime arithmeticRecordWord :=
  adaptWord_polyTime.comp BinaryRational.rationalWord_polyTime

def denominatorField (q : BinaryRational.Code) := trim (add q.denominatorMinusOne [true])

theorem denominatorField_value (q : BinaryRational.Code) :
    value (denominatorField q)=value q.denominatorMinusOne+1 := by
  simp [denominatorField,trim_value,add_value,value,bit]

theorem denominatorField_canonical (q : BinaryRational.Code) : Canonical (denominatorField q) :=
  trim_canonical _

theorem denominatorField_positive (q : BinaryRational.Code) : 0<value (denominatorField q) := by
  rw [denominatorField_value]
  omega

/-- Exact successful data transformation, including the unconsumed suffix. -/
theorem adaptWord_success (q : BinaryRational.Code) (tail : Word) :
    adaptWord (true::q.negative::pairWords q.numerator (pairWords q.denominatorMinusOne tail))=
      pairWords [true] (pairWords (encode q.negative q.numerator (denominatorField q)) tail) := by
  simp [adaptWord,scalarWord,pairWith,fieldsWord,signWord,numeratorWord,denominatorMinusOneWord,
    suffixWord,denominatorWord,headWord_spec,tailWord,oneWord_spec,addWord_pair,denominatorField,encode]

/-- The false tag is retained; the total payload is canonical arithmetic
zero with empty suffix. This transducer still halts true. -/
theorem adaptWord_failure :
    adaptWord [false]=pairWords [false] (pairWords (encode false [] [true]) []) := by
  have hempty := projections_malformed [] rfl
  have hone : trim (add [] [true])=[true] :=
    (BinaryRational.canonical_one_iff _ (trim_canonical _)).mp
      (by simp [trim_value,add_value,value,bit])
  simp [adaptWord,scalarWord,pairWith,fieldsWord,signWord,numeratorWord,denominatorMinusOneWord,
    suffixWord,denominatorWord,headWord_spec,tailWord,oneWord_spec,hempty.1,hempty.2,encode,hone]

theorem arithmeticRecordWord_success (bits : Word) (q : BinaryRational.Code) (tail : Word)
    (h : BinaryRational.parse bits=some (q,tail)) :
    arithmeticRecordWord bits=
      pairWords [true] (pairWords (encode q.negative q.numerator (denominatorField q)) tail) := by
  simpa only [arithmeticRecordWord,BinaryRational.rationalWord,h] using adaptWord_success q tail

theorem arithmeticRecordWord_failure (bits : Word) (h : BinaryRational.parse bits=none) :
    arithmeticRecordWord bits=pairWords [false] (pairWords (encode false [] [true]) []) := by
  simp only [arithmeticRecordWord,BinaryRational.rationalWord,h,adaptWord_failure]

theorem arithmeticRecordWord_tag (bits : Word) :
    firstWord (arithmeticRecordWord bits)=[(BinaryRational.parse bits).isSome] := by
  cases h : BinaryRational.parse bits with
  | none => simp [arithmeticRecordWord_failure bits h]
  | some p =>
    rcases p with ⟨q,tail⟩
    simp [arithmeticRecordWord_success bits q tail h]

/-- The field conversion denotes exactly the original CUN numeric rational. -/
theorem scalar_numeric_value (q : BinaryRational.Code) :
    signedValue q.negative q.numerator (denominatorField q)=q.numeric.value := by
  cases q with
  | mk negative n d =>
    cases negative
    · change mkRat (Int.ofNat (value n)) (value (denominatorField ⟨false,n,d⟩))=
        Rat.ofInt (Int.ofNat (value n))/Rat.ofInt (Int.ofNat (value d+1))
      rw [denominatorField_value]
      exact Rat.mkRat_eq_div _ _
    · change -mkRat (Int.ofNat (value n)) (value (denominatorField ⟨true,n,d⟩))=
        Rat.ofInt (-Int.ofNat (value n))/Rat.ofInt (Int.ofNat (value d+1))
      rw [denominatorField_value,Rat.neg_mkRat]
      exact Rat.mkRat_eq_div _ _

theorem parsed_scalar_canonical (bits : Word) (q : BinaryRational.Code) (tail : Word)
    (h : BinaryRational.parse bits=some (q,tail)) :
    Canonical q.numerator ∧ Canonical (denominatorField q) ∧
    0<value (denominatorField q) ∧
    Nat.gcd (value q.numerator) (value (denominatorField q))=1 ∧
    (value q.numerator=0 → q.negative=false) := by
  have hp := BinaryRational.parse_some bits q tail h
  have hc := hp.2.1
  change Nat.gcd (value q.numerator) (value q.denominatorMinusOne+1)=1 ∧
    (value q.numerator=0 → q.negative=false) at hc
  exact ⟨hp.2.2.1,denominatorField_canonical q,denominatorField_positive q,
    by rw [denominatorField_value]; exact hc.1,hc.2⟩

theorem denominatorField_length (q : BinaryRational.Code) :
    (denominatorField q).length≤q.denominatorMinusOne.length+2 := by
  have ht := trim_length (add q.denominatorMinusOne [true])
  have ha := add_length q.denominatorMinusOne [true]
  simp only [List.length_cons,List.length_nil] at ha
  unfold denominatorField
  omega

/-- The fully adapted record, tag and suffix have a linear bound in the
original syntactic input, independent of rational magnitudes. -/
theorem arithmeticRecordWord_length (bits : Word) :
    (arithmeticRecordWord bits).length≤8*bits.length+22 := by
  cases h : BinaryRational.parse bits with
  | none =>
    rw [arithmeticRecordWord_failure bits h]
    simp [encode,pairWords]
  | some p =>
    rcases p with ⟨q,tail⟩
    have hsize := (BinaryRational.parse_some bits q tail h).2.2.2.2
    have hd := denominatorField_length q
    rw [arithmeticRecordWord_success bits q tail h]
    simp only [encode,pairWords,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    omega

end ConvexUnfolding.SectionE.RationalParserArithmetic
