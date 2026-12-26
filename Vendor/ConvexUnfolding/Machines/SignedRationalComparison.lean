module

public import ConvexUnfolding.Machines.SignedRationalNormalization

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Actual registered signed rational comparison, including mixed signs, both
negative operands, and both spellings of zero. The input is the explicit
internal signed arithmetic format. All-word execution is polynomial; the
rational-order theorem requires positive denominators and does not claim
to validate CUN records or geometric layouts.
-/

@[expose] public section
namespace ConvexUnfolding.SectionE.SignedRationalComparison

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open RegisteredPairMaps
open RegisteredBooleanWords (combine combine_polyTime combine_spec)
open SignedRationalNormalization (encode signedValue)

def leftSign (w : Word) := SignedRationalNormalization.signWord (firstWord w)
def rightSign (w : Word) := SignedRationalNormalization.signWord (secondWord w)
def leftMagnitude (w : Word) := secondWord (firstWord w)
def rightMagnitude (w : Word) := secondWord (secondWord w)
def forwardWord (w : Word) := RationalComparison.comparisonWord (pairWith leftMagnitude rightMagnitude w)
def reverseWord (w : Word) := RationalComparison.comparisonWord (pairWith rightMagnitude leftMagnitude w)
def negativeOnly := combine (fun a b => a && !b) leftSign rightSign
def bothNegative := combine (· && ·) leftSign rightSign
def bothNonnegative := combine (fun a b => !a && !b) leftSign rightSign
def negativeOrder := combine (· && ·) bothNegative reverseWord
def nonnegativeOrder := combine (· && ·) bothNonnegative forwardWord
def comparisonWord := combine (· || ·) negativeOnly (combine (· || ·) negativeOrder nonnegativeOrder)

theorem leftSign_polyTime : PolyTime leftSign :=
  SignedRationalNormalization.signWord_polyTime.comp firstWord_polyTime
theorem rightSign_polyTime : PolyTime rightSign :=
  SignedRationalNormalization.signWord_polyTime.comp secondWord_polyTime
theorem leftMagnitude_polyTime : PolyTime leftMagnitude := secondWord_polyTime.comp firstWord_polyTime
theorem rightMagnitude_polyTime : PolyTime rightMagnitude := secondWord_polyTime.comp secondWord_polyTime
theorem forwardWord_polyTime : PolyTime forwardWord := by
  unfold forwardWord
  exact polyTime_comp (f:=pairWith leftMagnitude rightMagnitude) (g:=RationalComparison.comparisonWord)
    RationalComparison.comparisonWord_polyTime
    (pairWith_polyTime leftMagnitude rightMagnitude leftMagnitude_polyTime rightMagnitude_polyTime)
theorem reverseWord_polyTime : PolyTime reverseWord := by
  unfold reverseWord
  exact polyTime_comp (f:=pairWith rightMagnitude leftMagnitude) (g:=RationalComparison.comparisonWord)
    RationalComparison.comparisonWord_polyTime
    (pairWith_polyTime rightMagnitude leftMagnitude rightMagnitude_polyTime leftMagnitude_polyTime)
theorem negativeOnly_polyTime : PolyTime negativeOnly :=
  combine_polyTime _ _ _ leftSign_polyTime rightSign_polyTime
theorem bothNegative_polyTime : PolyTime bothNegative :=
  combine_polyTime _ _ _ leftSign_polyTime rightSign_polyTime
theorem bothNonnegative_polyTime : PolyTime bothNonnegative :=
  combine_polyTime _ _ _ leftSign_polyTime rightSign_polyTime
theorem negativeOrder_polyTime : PolyTime negativeOrder :=
  combine_polyTime _ _ _ bothNegative_polyTime reverseWord_polyTime
theorem nonnegativeOrder_polyTime : PolyTime nonnegativeOrder :=
  combine_polyTime _ _ _ bothNonnegative_polyTime forwardWord_polyTime
theorem comparisonWord_polyTime : PolyTime comparisonWord :=
  combine_polyTime _ _ _ negativeOnly_polyTime
    (combine_polyTime _ _ _ negativeOrder_polyTime nonnegativeOrder_polyTime)

def select (s t lt gt : Bool) : Bool :=
  (s && !t) || ((s && t && gt) || (!s && !t && lt))

theorem comparisonWord_encoded (s t : Bool) (n d m e : Word) :
    comparisonWord (pairWords (encode s n d) (encode t m e))=
      [select (s && decide (0<value n)) (t && decide (0<value m))
        (decide (value n*value e<value m*value d))
        (decide (value m*value d<value n*value e))] := by
  simp [comparisonWord,negativeOnly,negativeOrder,nonnegativeOrder,bothNegative,bothNonnegative,
    combine_spec,leftSign,rightSign,SignedRationalNormalization.signWord_spec,
    SignedRationalNormalization.rawNumerator,forwardWord,reverseWord,pairWith,
    leftMagnitude,rightMagnitude,encode,RationalComparison.comparisonWord_pair,select]

theorem effective_sign_value (s : Bool) (n d : Word) :
    signedValue (s && decide (0<value n)) n d=signedValue s n d := by
  by_cases hn : value n=0
  · cases s <;> simp [signedValue,hn]
  · have hp : 0<value n := Nat.pos_of_ne_zero hn
    cases s <;> simp [signedValue,hp]

theorem magnitude_nonnegative (n d : Word) :
    0≤mkRat (Int.ofNat (value n)) (value d) := by
  simpa only [Rat.divInt_ofNat,Int.ofNat_eq_natCast] using
    (Rat.divInt_nonneg (Int.natCast_nonneg (value n)) (Int.natCast_nonneg (value d)))

theorem magnitude_positive (n d : Word) (hn : 0<value n) (hd : 0<value d) :
    0<mkRat (Int.ofNat (value n)) (value d) := by
  have hz : mkRat (Int.ofNat (value n)) (value d)≠0 :=
    (Rat.mkRat_ne_zero (Nat.ne_of_gt hd)).mpr (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hn))
  exact Rat.lt_of_le_of_ne (magnitude_nonnegative n d) (Ne.symm hz)

theorem select_correct (x y : Rat) (s t : Bool) (hx : 0≤x) (hy : 0≤y)
    (hs : s=true → 0<x) (ht : t=true → 0<y) :
    select s t (decide (x<y)) (decide (y<x))=
      decide ((if s then -x else x)<(if t then -y else y)) := by
  cases s <;> cases t
  · simp [select]
  · have hneg : -y<0 := by
      simpa only [Rat.neg_zero] using (Rat.neg_lt_iff (a:=y) (b:=0)).mpr (ht rfl)
    have hnot : ¬x< -y := Rat.not_lt.mpr (Rat.le_trans (Rat.le_of_lt hneg) hx)
    simp [select,hnot]
  · have hneg : -x<0 := by
      simpa only [Rat.neg_zero] using (Rat.neg_lt_iff (a:=x) (b:=0)).mpr (hs rfl)
    have hlt : -x<y := Rat.not_le.mp (by
      intro hyx
      exact (Rat.not_le.mpr hneg) (Rat.le_trans hy hyx))
    simp [select,hlt]
  · simp [select,Rat.neg_lt_neg_iff]

/-- Exact signed rational comparison for arbitrary binary magnitude words
with positive denominators, without a reduced-input or no-negative-zero
premise. Every finite Boolean control path is executed by the program. -/
theorem comparisonWord_rat (s t : Bool) (n d m e : Word) (hd : 0<value d) (he : 0<value e) :
    comparisonWord (pairWords (encode s n d) (encode t m e))=
      [decide (signedValue s n d<signedValue t m e)] := by
  rw [comparisonWord_encoded]
  have hxy := RationalComparison.mkRat_lt_mkRat (value n) (value d) (value m) (value e) hd he
  have hyx := RationalComparison.mkRat_lt_mkRat (value m) (value e) (value n) (value d) he hd
  have hs : (s && decide (0<value n))=true → 0<mkRat (Int.ofNat (value n)) (value d) := by
    intro h
    exact magnitude_positive n d (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2) hd
  have ht : (t && decide (0<value m))=true → 0<mkRat (Int.ofNat (value m)) (value e) := by
    intro h
    exact magnitude_positive m e (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2) he
  have hc := select_correct _ _ (s && decide (0<value n)) (t && decide (0<value m))
    (magnitude_nonnegative n d) (magnitude_nonnegative m e) hs ht
  change select (s && decide (0<value n)) (t && decide (0<value m))
    (decide (mkRat (Int.ofNat (value n)) (value d)<mkRat (Int.ofNat (value m)) (value e)))
    (decide (mkRat (Int.ofNat (value m)) (value e)<mkRat (Int.ofNat (value n)) (value d)))=
    decide (signedValue (s && decide (0<value n)) n d<signedValue (t && decide (0<value m)) m e) at hc
  have hc' : select (s && decide (0<value n)) (t && decide (0<value m))
      (decide (value n*value e<value m*value d))
      (decide (value m*value d<value n*value e))=
      decide (signedValue s n d<signedValue t m e) := by
    simpa only [hxy,hyx,effective_sign_value] using hc
  rw [hc']

theorem comparisonWord_length (w : Word) : (comparisonWord w).length=1 := by
  simp [comparisonWord,combine_spec]

theorem comparisonWord_malformed (w : Word) (h : StackPair.decodePair w=none) :
    comparisonWord w=[false] := by
  obtain ⟨hfirst,hsecond⟩ := projections_malformed w h
  have hempty := projections_malformed [] rfl
  simp [comparisonWord,negativeOnly,negativeOrder,nonnegativeOrder,bothNegative,bothNonnegative,
    combine_spec,leftSign,rightSign,SignedRationalNormalization.signWord_spec,
    SignedRationalNormalization.rawNumerator,forwardWord,reverseWord,pairWith,
    leftMagnitude,rightMagnitude,hfirst,hsecond,hempty.1,hempty.2,
    RationalComparison.comparisonWord_malformed_left [] [] rfl,value]

end ConvexUnfolding.SectionE.SignedRationalComparison
