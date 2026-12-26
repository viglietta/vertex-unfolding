module

public import ConvexUnfolding.Machines.SupportingPlaneProgram

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Binary-label lookup in an encoded list

Labels are binary words read with the inherited little-endian
`BinaryArithmetic.value`; they need not be trimmed. Lists are
`RegisteredListFold.encodeList`.

Proved here, each with an unconditional all-input `PolyTime` theorem:

* `incWord`: binary successor, `value (incWord w) = value w + 1`;
* `binOf`: unary-to-binary conversion, `value (binOf u) = u.length`;
* `lenWord`: the unary length of an encoded list;
* `eqNatW`: the equality bit of two binary values;
* `capUnary`: the unary word of length `min (value label) xs.length`, computed
  by a fold over the list (so its size is bounded by the list, not by the
  label magnitude);
* `lookupWord`: `lookupWord (pairWords label (encodeList xs)) = xs.getD (value label) []`;
* `inBoundsWord`: the bounds bit `[decide (value label < xs.length)]`;
* `lookupWord_point`: on a represented vertex list and an in-bounds label the
  looked-up word represents `BinaryTarget.pointAt vs (value label)`.

All loops are `RegisteredListFold.foldWord` with a proved all-input additive
growth bound, or `RegisteredIteration.iterateWord` with an additive step.
Nothing here concerns hull scans, edges, traversal or the overlap checker.
-/

@[expose] public section
namespace ConvexUnfolding.SectionG.HullIndexing

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionF.SignedRationalField
open ConvexUnfolding.SectionF.SupportingPlaneProgram

/-! ### Words and lengths -/

/-- The unary word with `k` cells. -/
def unary (k : Nat) : Complexity.Word := List.replicate k true

@[simp] theorem unary_length (k : Nat) : (unary k).length=k := by simp [unary]

theorem unary_succ (k : Nat) : unary k++[true]=unary (k+1) := by
  simp [unary,List.replicate_succ']

/-- Re-pairing the two projections never grows a word by more than one cell. -/
theorem repair_length (a : Complexity.Word) :
    (pairWords (firstWord a) (secondWord a)).length≤a.length+1 := by
  cases h : StackPair.decodePair a with
  | none =>
    have hm := projections_malformed a h
    rw [hm.1,hm.2]
    simp [pairWords]
  | some p =>
    rcases p with ⟨x,y⟩
    have hw := (StackPair.decodePair_eq_some_iff a x y).mp h
    subst hw
    simp

theorem secondWord_length_le (a : Complexity.Word) : (secondWord a).length≤a.length := by
  have := projections_length a
  omega

theorem firstWord_length_le (a : Complexity.Word) : (firstWord a).length≤a.length := by
  have := projections_length a
  omega

/-! ### Binary successor and unary-to-binary conversion -/

/-- Binary successor (trimmed). -/
def incWord : Complexity.Word → Complexity.Word := totalOf (fun w => w) (constWord [true])

theorem incWord_eq (w : Complexity.Word) : incWord w=total w [true] := by
  simp [incWord,totalOf_spec,constWord]

theorem incWord_value (w : Complexity.Word) : value (incWord w)=value w+1 := by
  rw [incWord_eq,total_value]
  simp [value,bit]

theorem incWord_length (w : Complexity.Word) : (incWord w).length≤w.length+2 := by
  rw [incWord_eq]
  have := total_length w [true]
  simpa using this

theorem incWord_polyTime : PolyTime incWord :=
  totalOf_polyTime _ _ polyTime_id (constWord_polyTime _)

theorem iter_incWord_value (k : Nat) (a : Complexity.Word) :
    value (iter incWord k a)=value a+k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [iter_succ,ih,incWord_value]; omega

theorem iterateWord_incWord_polyTime : PolyTime (iterateWord incWord) :=
  iterateWord_polyTime_of_additive incWord incWord_polyTime 2 incWord_length

/-- The binary word whose value is the length of the argument. -/
def binOf (u : Complexity.Word) : Complexity.Word :=
  iterateWord incWord (pairWith (constWord []) (fun w => w) u)

theorem binOf_value (u : Complexity.Word) : value (binOf u)=u.length := by
  simp [binOf,pairWith,constWord,iter_incWord_value,value]

theorem binOf_polyTime : PolyTime binOf :=
  polyTime_comp (g:=iterateWord incWord) iterateWord_incWord_polyTime
    (pairWith_polyTime _ _ (constWord_polyTime []) polyTime_id)

@[simp] theorem binOf_unary_value (k : Nat) : value (binOf (unary k))=k := by
  rw [binOf_value,unary_length]

/-! ### Unary length of an encoded list -/

def lenStep : Complexity.Word → Complexity.Word :=
  fun w => appendWord (pairWith firstWord (constWord [true]) w)

theorem lenStep_pair (acc x : Complexity.Word) : lenStep (pairWords acc x)=acc++[true] := by
  simp [lenStep,pairWith,constWord]

theorem lenStep_polyTime : PolyTime lenStep :=
  polyTime_comp (g:=appendWord) appendWord_polyTime
    (pairWith_polyTime _ _ firstWord_polyTime (constWord_polyTime _))

/-- The unary length of an encoded list. -/
def lenWord (w : Complexity.Word) : Complexity.Word :=
  foldWord lenStep (pairWith (constWord []) (fun w => w) w)

theorem foldl_lenStep (xs : List Complexity.Word) (k : Nat) :
    xs.foldl (fun a x => lenStep (pairWords a x)) (unary k)=unary (k+xs.length) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,lenStep_pair,unary_succ,ih]
    simp only [List.length_cons]
    congr 1
    omega

theorem lenWord_spec (xs : List Complexity.Word) : lenWord (encodeList xs)=unary xs.length := by
  have h := foldl_lenStep xs 0
  simp only [Nat.zero_add] at h
  simp only [lenWord,pairWith,constWord,foldWord_spec]
  exact h

theorem lenWord_polyTime : PolyTime lenWord := by
  have hfold := foldWord_polyTime lenStep lenStep_polyTime 0 1 (by
    intro acc x
    simp [lenStep_pair])
  exact polyTime_comp (g:=foldWord lenStep) hfold
    (pairWith_polyTime _ _ (constWord_polyTime []) polyTime_id)

/-! ### Equality of binary values -/

/-- The bit `[value (f w) = value (g w)]`. -/
def eqNatW (f g : Complexity.Word → Complexity.Word) : Complexity.Word → Complexity.Word :=
  combine (fun a b => !a && !b) (lessOf f g) (lessOf g f)

theorem eqNatW_spec (f g : Complexity.Word → Complexity.Word) (w : Complexity.Word) :
    eqNatW f g w=[decide (value (f w)=value (g w))] := by
  rw [eqNatW,combine_spec,lessOf_spec,lessOf_spec]
  by_cases h1 : value (f w)<value (g w)
  · have h3 : value (f w)≠value (g w) := by omega
    simp [h1,h3]
  · by_cases h2 : value (g w)<value (f w)
    · have h3 : value (f w)≠value (g w) := by omega
      simp [h1,h2,h3]
    · have h3 : value (f w)=value (g w) := by omega
      simp [h3]

theorem eqNatW_polyTime (f g : Complexity.Word → Complexity.Word) (hf : PolyTime f)
    (hg : PolyTime g) : PolyTime (eqNatW f g) :=
  combine_polyTime _ _ _ (lessOf_polyTime f g hf hg) (lessOf_polyTime g f hg hf)

/-! ### The capped unary form of a binary label -/

/-- One round on `pairWords (pairWords label counter) element`: extend the
unary counter while its value is below the label. -/
def capStep : Complexity.Word → Complexity.Word :=
  pairWith (fun w => firstWord (firstWord w))
    (condWord (lessOf (fun w => binOf (secondWord (firstWord w))) (fun w => firstWord (firstWord w)))
      (fun w => appendWord (pairWith (fun w => secondWord (firstWord w)) (constWord [true]) w))
      (fun w => secondWord (firstWord w)))

theorem capStep_pair (lab u x : Complexity.Word) :
    capStep (pairWords (pairWords lab u) x)=
      pairWords lab (if u.length<value lab then u++[true] else u) := by
  simp [capStep,pairWith,condWord_spec,lessOf_spec,binOf_value,constWord]

theorem capStep_polyTime : PolyTime capStep :=
  pairWith_polyTime _ _ (firstWord_polyTime.comp firstWord_polyTime)
    (condWord_polyTime _ _ _
      (lessOf_polyTime _ _ (polyTime_comp (g:=binOf) binOf_polyTime
        (secondWord_polyTime.comp firstWord_polyTime))
        (firstWord_polyTime.comp firstWord_polyTime))
      (polyTime_comp (g:=appendWord) appendWord_polyTime
        (pairWith_polyTime _ _ (secondWord_polyTime.comp firstWord_polyTime) (constWord_polyTime _)))
      (secondWord_polyTime.comp firstWord_polyTime))

theorem capStep_growth (acc x : Complexity.Word) :
    (capStep (pairWords acc x)).length≤acc.length+0*x.length+2 := by
  have hr := repair_length acc
  simp only [capStep,pairWith,firstWord_pair,condWord_spec] at hr ⊢
  rw [Complexity.pairWords_length] at hr
  split
  · simp only [appendWord_pair,constWord,Complexity.pairWords_length,
      List.length_append,List.length_cons,List.length_nil] at hr ⊢
    omega
  · simp only [Complexity.pairWords_length] at hr ⊢
    omega

theorem foldl_capStep (lab : Complexity.Word) (xs : List Complexity.Word) (k : Nat)
    (hk : k≤value lab) :
    xs.foldl (fun a x => capStep (pairWords a x)) (pairWords lab (unary k))=
      pairWords lab (unary (min (value lab) (k+xs.length))) := by
  induction xs generalizing k with
  | nil => simp [Nat.min_eq_right hk]
  | cons x xs ih =>
    rw [List.foldl_cons,capStep_pair,unary_length]
    by_cases h : k<value lab
    · simp only [h,↓reduceIte]
      rw [unary_succ,ih (k+1) (by omega)]
      simp only [List.length_cons]
      congr 3
      omega
    · simp only [h,↓reduceIte]
      have he : k=value lab := by omega
      rw [ih k hk]
      congr 2
      omega

/-- Input `pairWords label (encodeList xs)`; output the unary word of length
`min (value label) xs.length`. -/
def capUnary (w : Complexity.Word) : Complexity.Word :=
  secondWord (foldWord capStep (pairWith (pairWith firstWord (constWord [])) secondWord w))

theorem capUnary_spec (lab : Complexity.Word) (xs : List Complexity.Word) :
    capUnary (pairWords lab (encodeList xs))=unary (min (value lab) xs.length) := by
  have h := foldl_capStep lab xs 0 (Nat.zero_le _)
  simp only [Nat.zero_add] at h
  simp only [capUnary,pairWith,firstWord_pair,secondWord_pair,constWord,foldWord_spec]
  change secondWord (List.foldl (fun a x => capStep (pairWords a x)) (pairWords lab (unary 0)) xs)=_
  rw [h,secondWord_pair]

theorem capUnary_polyTime : PolyTime capUnary := by
  have hfold := foldWord_polyTime capStep capStep_polyTime 0 2 capStep_growth
  exact polyTime_comp (g:=secondWord) secondWord_polyTime
    (polyTime_comp (g:=foldWord capStep) hfold
      (pairWith_polyTime _ _ (pairWith_polyTime _ _ firstWord_polyTime (constWord_polyTime _))
        secondWord_polyTime))

/-! ### Stage 1: binary-label lookup and bounds check -/

/-- Input `pairWords label (encodeList xs)`; output the element at the binary
label, or the empty word when the label is out of bounds. -/
def lookupWord (w : Complexity.Word) : Complexity.Word := nthWord (pairWith secondWord capUnary w)

theorem getD_min (xs : List Complexity.Word) (v : Nat) :
    xs.getD (min v xs.length) []=xs.getD v [] := by
  by_cases h : v<xs.length
  · rw [Nat.min_eq_left (by omega)]
  · rw [Nat.min_eq_right (by omega)]
    simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (show xs.length≤v by omega)]

theorem lookupWord_spec (lab : Complexity.Word) (xs : List Complexity.Word) :
    lookupWord (pairWords lab (encodeList xs))=xs.getD (value lab) [] := by
  simp only [lookupWord,pairWith,secondWord_pair,capUnary_spec,nthWord_spec,unary_length,getD_min]

theorem lookupWord_polyTime : PolyTime lookupWord :=
  polyTime_comp (g:=nthWord) nthWord_polyTime
    (pairWith_polyTime _ _ secondWord_polyTime capUnary_polyTime)

/-- Input `pairWords label (encodeList xs)`; output `[value label < xs.length]`. -/
def inBoundsWord : Complexity.Word → Complexity.Word :=
  lessOf firstWord (fun w => binOf (lenWord (secondWord w)))

theorem inBoundsWord_spec (lab : Complexity.Word) (xs : List Complexity.Word) :
    inBoundsWord (pairWords lab (encodeList xs))=[decide (value lab<xs.length)] := by
  simp [inBoundsWord,lessOf_spec,lenWord_spec,binOf_value]

theorem inBoundsWord_polyTime : PolyTime inBoundsWord :=
  lessOf_polyTime _ _ firstWord_polyTime
    (polyTime_comp (g:=binOf) binOf_polyTime (polyTime_comp (g:=lenWord) lenWord_polyTime
      secondWord_polyTime))

/-! ### Represented vertex lists -/

theorem pointList_length {ws : List Complexity.Word} {vs : List Q3} (h : PointList ws vs) :
    ws.length=vs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem pointList_getD {ws : List Complexity.Word} {vs : List Q3} (h : PointList ws vs) :
    ∀(i : Nat), i<vs.length → RepresentsPoint (ws.getD i []) (BinaryTarget.pointAt vs i) := by
  induction h with
  | nil => intro i hi; simp at hi
  | cons hp _ ih =>
    intro i hi
    cases i with
    | zero => simpa [BinaryTarget.pointAt] using hp
    | succ i =>
      have := ih i (by simpa using hi)
      simpa [BinaryTarget.pointAt] using this

theorem pointList_drop {ws : List Complexity.Word} {vs : List Q3} (h : PointList ws vs) :
    ∀(k : Nat), PointList (ws.drop k) (vs.drop k) := by
  induction h with
  | nil => intro k; simpa using PointList.nil
  | cons hp hrest ih =>
    intro k
    cases k with
    | zero => simpa using PointList.cons hp hrest
    | succ k => simpa using ih k

/-- Stage 1 meaning on a represented vertex list: an in-bounds binary label
looks up a word representing the original `pointAt`. -/
theorem lookupWord_point (ws : List Complexity.Word) (vs : List Q3) (hvs : PointList ws vs)
    (lab : Complexity.Word) (hlab : value lab<vs.length) :
    RepresentsPoint (lookupWord (pairWords lab (encodeList ws)))
      (BinaryTarget.pointAt vs (value lab)) := by
  rw [lookupWord_spec]
  exact pointList_getD hvs (value lab) hlab

end ConvexUnfolding.SectionG.HullIndexing
