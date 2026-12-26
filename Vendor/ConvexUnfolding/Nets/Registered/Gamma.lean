module

public import ConvexUnfolding.Nets.Registered.Encode
public import ConvexUnfolding.Machines.SignedRationalField
public import ConvexUnfolding.Machines.RegisteredIteration
public import ConvexUnfolding.Machines.RegisteredWordViews

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Registered Elias-gamma serialization of binary numbers

Module `ConvexUnfolding.Nets.Registered.Gamma`.

This module provides the registered conversion.

Proved (all-input `PolyTime`, no hypothesis):
* `pairShape : 2*|firstWord w|+|secondWord w| ≤ |w|` for every word;
* `shiftW t w = (w.map t).reverse` (`shiftW_spec`), registered (`shiftW_polyTime`): one
  bounded iteration of `shiftStep t`, whose state grows by at most 3 cells per round;
* `succW w`: `value (succW w) = value w + 1`, canonical;
* `gammaW w = BinarySource.encodeNat (value w)` for **every** word `w` (`gammaW_spec`),
  `gammaW_polyTime`, and `gammaW_length : |gammaW w| ≤ 2|w|+3`;
* `decW w`: `value (decW w) = value w - 1`, `|decW w| ≤ |w|+1`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionE.RegisteredWordViews (tailWord tailWord_polyTime)
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.SignedRationalField (totalOf totalOf_polyTime totalOf_spec total
  total_value total_length differenceOf differenceOf_polyTime differenceOf_spec)

/-! ## Pair shape -/

theorem pairShape (w : W) : 2*(firstWord w).length+(secondWord w).length≤w.length := by
  cases h : StackPair.decodePair w with
  | none =>
    simp [firstWord,secondWord,TargetRuntime.BinaryArithmetic.PairArithmetic.wordFunction,h]
  | some p =>
    rcases p with ⟨a,b⟩
    have hw := (StackPair.decodePair_eq_some_iff w a b).mp h
    subst w
    rw [firstWord_pair,secondWord_pair]
    simp [pairWords]
    omega

/-! ## Registered bit shifting (reverse and constant maps) -/

/-- Move the head bit of the second field, transformed by `t`, to the front of the first. -/
def shiftStep (t : Bool → Bool) : W → W :=
  pairWith (fun a => appendWord (pairWith (combine (fun b _ => t b) secondWord secondWord) firstWord a))
    (fun a => tailWord (secondWord a))

theorem shiftStep_polyTime (t : Bool → Bool) : PolyTime (shiftStep t) :=
  pairWith_polyTime _ _
    (polyTime_comp (g:=appendWord) appendWord_polyTime
      (pairWith_polyTime _ _ (combine_polyTime _ _ _ secondWord_polyTime secondWord_polyTime)
        firstWord_polyTime))
    (polyTime_comp (g:=tailWord) tailWord_polyTime secondWord_polyTime)

theorem shiftStep_cons (t : Bool → Bool) (acc rest : W) (b : Bool) :
    shiftStep t (pairWords acc (b::rest))=pairWords (t b::acc) rest := by
  simp [shiftStep,pairWith,combine_spec,tailWord]

theorem shiftStep_length (t : Bool → Bool) (a : W) : (shiftStep t a).length≤a.length+3 := by
  have h := pairShape a
  simp only [shiftStep,pairWith,combine_spec,appendWord_pair,pairWords_length_eq,tailWord]
  simp only [List.length_append,List.length_cons,List.length_nil,List.length_tail]
  omega
where
  pairWords_length_eq : ∀ x y : W, (pairWords x y).length=2*x.length+1+y.length := by
    intro x y; simp [pairWords]; omega

theorem iter_shiftStep (t : Bool → Bool) :
    ∀ (rest acc : W), iter (shiftStep t) rest.length (pairWords acc rest)=
      pairWords ((rest.map t).reverse++acc) [] := by
  intro rest
  induction rest with
  | nil => intro acc; simp
  | cons b rest ih =>
    intro acc
    rw [List.length_cons,iter_succ,shiftStep_cons,ih]
    simp

/-- `shiftW t w = (w.map t).reverse`. -/
def shiftW (t : Bool → Bool) (w : W) : W :=
  firstWord (iterateWith (shiftStep t) (pairWith (constWord []) (fun w => w)) (fun w => w) w)

theorem shiftW_spec (t : Bool → Bool) (w : W) : shiftW t w=(w.map t).reverse := by
  simp [shiftW,iterateWith,pairWith,constWord,iter_shiftStep]

theorem shiftW_polyTime (t : Bool → Bool) : PolyTime (shiftW t) :=
  polyTime_comp (g:=firstWord) firstWord_polyTime
    (iterateWith_polyTime _ _ _
      (iterateWord_polyTime_of_additive _ (shiftStep_polyTime t) 3 (shiftStep_length t))
      (pairWith_polyTime _ _ (constWord_polyTime []) polyTime_id) polyTime_id)

/-! ## Successor and predecessor -/

/-- `value (succW w) = value w + 1`, canonical (trimmed). -/
def succW : W → W := totalOf (fun w => w) (constWord [true])

theorem succW_eq (w : W) : succW w=trim (add w [true]) := by
  simp [succW,totalOf_spec,total,constWord]

theorem succW_value (w : W) : value (succW w)=value w+1 := by
  rw [succW_eq,trim_value,add_value]; rfl

theorem succW_length (w : W) : (succW w).length≤w.length+2 := by
  rw [succW_eq]
  have h1 := trim_length (add w [true])
  have h2 := add_length w [true]
  simp at h2
  omega

theorem succW_polyTime : PolyTime succW :=
  totalOf_polyTime _ _ polyTime_id (constWord_polyTime _)

/-- `value (decW w) = value w - 1` (truncated). -/
def decW : W → W := differenceOf (fun w => w) (constWord [true])

theorem decW_eq (w : W) : decW w=subtract w [true] := by
  simp [decW,differenceOf_spec,constWord]

theorem decW_value (w : W) : value (decW w)=value w-1 := by
  rw [decW_eq,subtract_value]; rfl

theorem decW_length (w : W) : (decW w).length≤w.length+1 := by
  rw [decW_eq]
  have h := subtract_length w [true]
  simpa using h

theorem decW_polyTime : PolyTime decW :=
  differenceOf_polyTime _ _ polyTime_id (constWord_polyTime _)

/-! ## Gamma code -/

theorem value_append_true_pos (bs : W) : 1≤value (bs++[true]) := by
  induction bs with
  | nil => decide
  | cons c bs ih =>
    show 1≤bit c+2*value (bs++[true])
    omega

theorem binaryTail_value_append (bs : W) :
    BinarySource.binaryTail (value (bs++[true]))=bs.reverse := by
  induction bs with
  | nil =>
    have h1 : value ([]++[true])=1 := by decide
    rw [h1,BinarySource.binaryTail]
    simp
  | cons c bs ih =>
    have hm := value_append_true_pos bs
    have hv : value ((c::bs)++[true])=bit c+2*value (bs++[true]) := rfl
    have hb : bit c≤1 := by cases c <;> simp [bit]
    rw [hv,BinarySource.binaryTail,ite_eq_right (by omega)]
    have h1 : (bit c+2*value (bs++[true]))/2=value (bs++[true]) := by omega
    have h2 : decide ((bit c+2*value (bs++[true]))%2=1)=c := by
      cases c <;> simp [bit] <;> omega
    rw [h1,h2,ih]
    simp

theorem encodeNat_of_canonical (bs : W) :
    BinarySource.encodeNat (value (bs++[true])-1)=List.replicate bs.length false++true::bs.reverse := by
  have hm := value_append_true_pos bs
  have he : value (bs++[true])-1+1=value (bs++[true]) := by omega
  simp only [BinarySource.encodeNat,he,binaryTail_value_append]
  simp

/-- Registered gamma code of the number held by a binary word. -/
def gammaW (w : W) : W :=
  appendWord (pairWith (fun w => tailWord (shiftW (fun _ => false) (succW w)))
    (fun w => shiftW (fun b => b) (succW w)) w)

theorem gammaW_polyTime : PolyTime gammaW :=
  polyTime_comp (g:=appendWord) appendWord_polyTime
    (pairWith_polyTime _ _
      (polyTime_comp (g:=tailWord) tailWord_polyTime
        (polyTime_comp (g:=shiftW (fun _ => false)) (shiftW_polyTime _) succW_polyTime))
      (polyTime_comp (g:=shiftW (fun b => b)) (shiftW_polyTime _) succW_polyTime))

theorem gammaW_spec (w : W) : gammaW w=BinarySource.encodeNat (value w) := by
  have hc := trim_canonical (add w [true])
  rw [← succW_eq] at hc
  have hv := succW_value w
  rcases hc with h0|⟨bs,hbs⟩
  · rw [h0] at hv; simp [value] at hv
  · have hn : value w=value (bs++[true])-1 := by rw [← hbs,hv]; omega
    rw [hn,encodeNat_of_canonical]
    simp only [gammaW,pairWith,appendWord_pair,shiftW_spec,hbs,tailWord]
    simp [List.map_const']

theorem gammaW_length (w : W) : (gammaW w).length≤2*w.length+3 := by
  have h := succW_length w
  simp only [gammaW,pairWith,appendWord_pair,shiftW_spec,tailWord,List.length_append,
    List.length_tail,List.length_reverse,List.length_map]
  omega

end ConvexUnfolding.SectionI.Reg
