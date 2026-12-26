module

public import ConvexUnfolding.Machines.RegisteredBooleanWords
public import ConvexUnfolding.Machines.RationalComparison

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Actual registered signed rational normalization. Arithmetic fields use
`pairWords [negative] (pairWords numerator denominator)`, with the denominator
itself in binary. This internal representation is explicitly distinct from
the original CUN gamma records and their denominator-minus-one field.
No syntax-to-arithmetic stream adapter or geometric verifier is asserted.
-/

@[expose] public section
namespace ConvexUnfolding.SectionE.SignedRationalNormalization

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open RegisteredPairMaps

def encode (negative : Bool) (n d : Word) := pairWords [negative] (pairWords n d)
def signedValue (negative : Bool) (n d : Word) : Rat :=
  if negative then -(mkRat (Int.ofNat (value n)) (value d))
  else mkRat (Int.ofNat (value n)) (value d)

def rawNumerator (w : Word) := firstWord (secondWord w)
def nonzeroWord (w : Word) := compareWord (pairWith RegisteredBooleanWords.emptyWord rawNumerator w)
def signWord (w : Word) :=
  RegisteredBooleanWords.word (· && ·) (pairWith firstWord nonzeroWord w)
def magnitudeWord (w : Word) := RationalNormalization.normalizeWord (secondWord w)
def normalizeWord : Word → Word := pairWith signWord magnitudeWord

theorem rawNumerator_polyTime : PolyTime rawNumerator := firstWord_polyTime.comp secondWord_polyTime
theorem nonzeroWord_polyTime : PolyTime nonzeroWord :=
  compareWord_polyTime.comp (pairWith_polyTime RegisteredBooleanWords.emptyWord rawNumerator
    RegisteredBooleanWords.emptyWord_polyTime rawNumerator_polyTime)
theorem signWord_polyTime : PolyTime signWord :=
  (RegisteredBooleanWords.word_polyTime (· && ·)).comp
    (pairWith_polyTime firstWord nonzeroWord firstWord_polyTime nonzeroWord_polyTime)
theorem magnitudeWord_polyTime : PolyTime magnitudeWord :=
  RationalNormalization.normalizeWord_polyTime.comp secondWord_polyTime
theorem normalizeWord_polyTime : PolyTime normalizeWord :=
  pairWith_polyTime signWord magnitudeWord signWord_polyTime magnitudeWord_polyTime

theorem nonzeroWord_spec (w : Word) :
    nonzeroWord w=[decide (0<value (rawNumerator w))] := by
  simp [nonzeroWord,pairWith,compareWord,RegisteredBooleanWords.emptyWord,less_eq_decide,value]
  rfl

theorem signWord_spec (w : Word) :
    signWord w=[(firstWord w).headD false && decide (0<value (rawNumerator w))] := by
  simp [signWord,pairWith,nonzeroWord_spec]

theorem normalizeWord_encoded (negative : Bool) (n d : Word) :
    normalizeWord (encode negative n d)=
      encode (negative && decide (0<value n)) (quotient n (gcdWords n d))
        (quotient d (gcdWords n d)) := by
  simp [normalizeWord,pairWith,signWord_spec,magnitudeWord,encode,rawNumerator,
    RationalNormalization.normalizeWord_pair]

theorem normalized_value (negative : Bool) (n d : Word) (hd : 0<value d) :
    signedValue (negative && decide (0<value n)) (quotient n (gcdWords n d))
        (quotient d (gcdWords n d))=signedValue negative n d := by
  have hv := RationalNormalization.normalized_rat_value n d hd
  rw [RationalNormalization.numeratorWord_pair,RationalNormalization.denominatorWord_pair] at hv
  simp only [signedValue,hv]
  by_cases hn : value n=0
  · simp [hn]
  · have hp : 0<value n := Nat.pos_of_ne_zero hn
    cases negative <;> simp [hp]

theorem normalized_zero_sign (negative : Bool) (n d : Word)
    (h : value (quotient n (gcdWords n d))=0) :
    (negative && decide (0<value n))=false := by
  have hr := (RationalNormalization.normalized_reconstructs n d).1
  rw [RationalNormalization.numeratorWord_pair,h,Nat.zero_mul] at hr
  rw [hr.symm]
  cases negative <;> rfl

/-- Positive-denominator inputs have canonical binary fields, positive
reduced denominator, gcd one, and no negative zero. -/
theorem normalized_fields (negative : Bool) (n d : Word) (hd : 0<value d) :
    Canonical (quotient n (gcdWords n d)) ∧ Canonical (quotient d (gcdWords n d)) ∧
    0<value (quotient d (gcdWords n d)) ∧
    Nat.gcd (value (quotient n (gcdWords n d))) (value (quotient d (gcdWords n d)))=1 ∧
    (value (quotient n (gcdWords n d))=0 → (negative && decide (0<value n))=false) := by
  exact ⟨quotient_canonical _ _,quotient_canonical _ _,
    by simpa using RationalNormalization.normalized_positive_denominator n d hd,
    by simpa using RationalNormalization.normalized_coprime n d hd,
    normalized_zero_sign negative n d⟩

theorem normalizeWord_zero (negative : Bool) (n d : Word) (hn : value n=0) (hd : 0<value d) :
    normalizeWord (encode negative n d)=encode false [] [true] := by
  obtain ⟨hz,ho⟩ := RationalNormalization.normalized_zero n d hn hd
  rw [RationalNormalization.numeratorWord_pair] at hz
  rw [RationalNormalization.denominatorWord_pair] at ho
  simp [normalizeWord_encoded,hn,hz,ho]

theorem normalizeWord_malformed (w : Word) (h : StackPair.decodePair w=none) :
    normalizeWord w=encode false [] [] := by
  obtain ⟨hfirst,hsecond⟩ := projections_malformed w h
  have hempty := projections_malformed [] rfl
  simp [normalizeWord,pairWith,signWord_spec,magnitudeWord,rawNumerator,hfirst,hsecond,
    hempty.1,RationalNormalization.normalizeWord_malformed [] rfl,encode,value]

theorem normalizeWord_malformed_magnitude (sign magnitude : Word)
    (h : StackPair.decodePair magnitude=none) :
    normalizeWord (pairWords sign magnitude)=encode false [] [] := by
  have hf := (projections_malformed magnitude h).1
  simp [normalizeWord,pairWith,signWord_spec,magnitudeWord,rawNumerator,hf,
    RationalNormalization.normalizeWord_malformed magnitude h,encode,value]

theorem normalizeWord_length (w : Word) : (normalizeWord w).length≤6*w.length+4 := by
  have hp := projections_length w
  have hm := RationalNormalization.normalizeWord_length (secondWord w)
  have hs : (signWord w).length=1 := by rw [signWord_spec]; rfl
  simp only [normalizeWord,pairWith,pairWords,List.length_append,List.length_replicate,List.length_cons,hs]
  unfold magnitudeWord
  omega

end ConvexUnfolding.SectionE.SignedRationalNormalization
