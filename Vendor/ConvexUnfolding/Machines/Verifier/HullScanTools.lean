module

public import ConvexUnfolding.Machines.Verifier.HullIndexing

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Registered indexed scans, counts, first-match search and pairwise checks

Generic registered list programs used by the hull scan (verifier
stage 3). Every program is a `RegisteredListFold.foldWord` whose step has a
proved all-input additive growth bound, so every `PolyTime` theorem holds on
every input word, malformed ones included.

* `idxScan op start test`: on `pairWords (pairWords ctx (unary k)) (encodeList xs)`
  the test receives `pairWords ctx (pairWords (unary (k+i)) xs[i])`; the index
  is a unary counter carried in the accumulator. `allIdx_spec`, `anyIdx_spec`.
* `countWith test`: the unary count of list elements accepted with context.
* `findWith test`: the first accepted element, as `pairWords [found] element`,
  exactly as `List.find?`.
* `pairwiseWord rel`: the bit of `List.Pairwise` for a registered relation on
  the elements of an encoded list (`pairwiseWord_spec`).
* `RepList`: elementwise representation of a list (a local replacement for the
  absent `List.Forall₂`), with transfer lemmas for `all`, `any`, `Pairwise`,
  `find?`, `countP`, `drop` and `getD`.
* `eq_of_pairwise_mem`: two lists that are pairwise ordered by an irreflexive
  asymmetric relation and have the same members are equal.

Nothing here refers to a specific target definition.
-/

@[expose] public section
namespace ConvexUnfolding.SectionG.HullScanTools

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionG.HullIndexing

/-! ### Indexed scans with a unary counter -/

def ixCtx (w : Complexity.Word) := firstWord (firstWord w)
def ixCnt (w : Complexity.Word) := firstWord (secondWord (firstWord w))
def ixBit (w : Complexity.Word) := secondWord (secondWord (firstWord w))

theorem ixCtx_polyTime : PolyTime ixCtx := firstWord_polyTime.comp firstWord_polyTime
theorem ixCnt_polyTime : PolyTime ixCnt :=
  polyTime_comp (g:=fun v => firstWord (secondWord v)) (firstWord_polyTime.comp secondWord_polyTime)
    firstWord_polyTime
theorem ixBit_polyTime : PolyTime ixBit :=
  polyTime_comp (g:=fun v => secondWord (secondWord v)) (secondWord_polyTime.comp secondWord_polyTime)
    firstWord_polyTime

/-- The test argument `pairWords ctx (pairWords counter element)`. -/
def ixArg (w : Complexity.Word) := pairWith ixCtx (pairWith ixCnt secondWord) w

theorem ixArg_polyTime : PolyTime ixArg :=
  pairWith_polyTime _ _ ixCtx_polyTime (pairWith_polyTime _ _ ixCnt_polyTime secondWord_polyTime)

def ixStep (op : Bool → Bool → Bool) (test : Complexity.Word → Complexity.Word) :
    Complexity.Word → Complexity.Word :=
  pairWith ixCtx
    (pairWith (fun w => appendWord (pairWith ixCnt (constWord [true]) w))
      (combine op ixBit (fun w => test (ixArg w))))

theorem ixStep_pair (op : Bool → Bool → Bool) (test : Complexity.Word → Complexity.Word)
    (ctx u b x : Complexity.Word) :
    ixStep op test (pairWords (pairWords ctx (pairWords u b)) x)=
      pairWords ctx (pairWords (u++[true])
        [op (b.headD false) ((test (pairWords ctx (pairWords u x))).headD false)]) := by
  simp [ixStep,ixArg,ixCtx,ixCnt,ixBit,pairWith,combine_spec,constWord]

theorem ixStep_polyTime (op : Bool → Bool → Bool) (test : Complexity.Word → Complexity.Word)
    (ht : PolyTime test) : PolyTime (ixStep op test) :=
  pairWith_polyTime _ _ ixCtx_polyTime
    (pairWith_polyTime _ _
      (polyTime_comp (g:=appendWord) appendWord_polyTime
        (pairWith_polyTime _ _ ixCnt_polyTime (constWord_polyTime _)))
      (combine_polyTime _ _ _ ixBit_polyTime (polyTime_comp (g:=test) ht ixArg_polyTime)))

theorem ixStep_growth (op : Bool → Bool → Bool) (test : Complexity.Word → Complexity.Word)
    (acc x : Complexity.Word) :
    (ixStep op test (pairWords acc x)).length≤acc.length+0*x.length+5 := by
  have hr := repair_length acc
  have hd := firstWord_double_length (secondWord acc)
  simp only [ixStep,pairWith,ixCtx,ixCnt,firstWord_pair,appendWord_pair,constWord,combine_spec,
    Complexity.pairWords_length,List.length_append,List.length_cons,List.length_nil] at hr hd ⊢
  omega

/-- Recursive meaning of an indexed fold. -/
def idxFold (op : Bool → Bool → Bool) (p : Nat → Complexity.Word → Bool) :
    Nat → Bool → List Complexity.Word → Bool
  | _, b, [] => b
  | k, b, x::xs => idxFold op p (k+1) (op b (p k x)) xs

theorem foldl_ixStep (op : Bool → Bool → Bool) (test : Complexity.Word → Complexity.Word)
    (ctx : Complexity.Word) (xs : List Complexity.Word) (k : Nat) (b : Bool) :
    xs.foldl (fun a x => ixStep op test (pairWords a x)) (pairWords ctx (pairWords (unary k) [b]))=
      pairWords ctx (pairWords (unary (k+xs.length))
        [idxFold op (fun i x => (test (pairWords ctx (pairWords (unary i) x))).headD false) k b xs]) := by
  induction xs generalizing k b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ixStep_pair,unary_succ]
    simp only [List.headD_cons]
    rw [ih (k+1)]
    simp only [List.length_cons,idxFold]
    congr 3
    omega

/-- Input `pairWords (pairWords ctx counter) (encodeList xs)`. -/
def idxScan (op : Bool → Bool → Bool) (start : Bool) (test : Complexity.Word → Complexity.Word)
    (w : Complexity.Word) : Complexity.Word :=
  secondWord (secondWord (foldWord (ixStep op test)
    (pairWith (pairWith (fun w => firstWord (firstWord w))
      (pairWith (fun w => secondWord (firstWord w)) (constWord [start]))) secondWord w)))

theorem idxScan_spec (op : Bool → Bool → Bool) (start : Bool) (test : Complexity.Word → Complexity.Word)
    (ctx : Complexity.Word) (k : Nat) (xs : List Complexity.Word) :
    idxScan op start test (pairWords (pairWords ctx (unary k)) (encodeList xs))=
      [idxFold op (fun i x => (test (pairWords ctx (pairWords (unary i) x))).headD false) k start xs] := by
  simp only [idxScan,pairWith,firstWord_pair,secondWord_pair,constWord,foldWord_spec,foldl_ixStep]

theorem idxScan_polyTime (op : Bool → Bool → Bool) (start : Bool)
    (test : Complexity.Word → Complexity.Word) (ht : PolyTime test) :
    PolyTime (idxScan op start test) := by
  have hfold := foldWord_polyTime (ixStep op test) (ixStep_polyTime op test ht) 0 5
    (ixStep_growth op test)
  exact polyTime_comp (g:=fun v => secondWord (secondWord v))
    (secondWord_polyTime.comp secondWord_polyTime)
    (polyTime_comp (g:=foldWord (ixStep op test)) hfold
      (pairWith_polyTime _ _
        (pairWith_polyTime _ _ (firstWord_polyTime.comp firstWord_polyTime)
          (pairWith_polyTime _ _ (secondWord_polyTime.comp firstWord_polyTime) (constWord_polyTime _)))
        secondWord_polyTime))

theorem idxFold_and (p : Nat → Complexity.Word → Bool) :
    ∀(xs : List Complexity.Word) (k : Nat) (b : Bool),
      idxFold (· && ·) p k b xs=true ↔
        b=true ∧ ∀i, i<xs.length → p (k+i) (xs.getD i [])=true := by
  intro xs
  induction xs with
  | nil => intro k b; simp [idxFold]
  | cons x xs ih =>
    intro k b
    rw [idxFold,ih (k+1)]
    simp only [Bool.and_eq_true,List.length_cons]
    constructor
    · rintro ⟨⟨hb,hx⟩,hall⟩
      refine ⟨hb,?_⟩
      intro i hi
      cases i with
      | zero => simpa using hx
      | succ i =>
        have := hall i (by omega)
        simpa [Nat.add_assoc,Nat.add_comm 1 i] using this
    · rintro ⟨hb,hall⟩
      refine ⟨⟨hb,by simpa using hall 0 (by omega)⟩,?_⟩
      intro i hi
      have := hall (i+1) (by omega)
      simpa [Nat.add_assoc,Nat.add_comm 1 i] using this

theorem idxFold_or (p : Nat → Complexity.Word → Bool) :
    ∀(xs : List Complexity.Word) (k : Nat) (b : Bool),
      idxFold (· || ·) p k b xs=true ↔
        b=true ∨ ∃i, i<xs.length ∧ p (k+i) (xs.getD i [])=true := by
  intro xs
  induction xs with
  | nil => intro k b; simp [idxFold]
  | cons x xs ih =>
    intro k b
    rw [idxFold,ih (k+1)]
    simp only [Bool.or_eq_true,List.length_cons]
    constructor
    · rintro ((hb | hx) | ⟨i,hi,hp⟩)
      · exact Or.inl hb
      · exact Or.inr ⟨0,by omega,by simpa using hx⟩
      · refine Or.inr ⟨i+1,by omega,?_⟩
        simpa [Nat.add_assoc,Nat.add_comm 1 i] using hp
    · rintro (hb | ⟨i,hi,hp⟩)
      · exact Or.inl (Or.inl hb)
      · cases i with
        | zero => exact Or.inl (Or.inr (by simpa using hp))
        | succ i =>
          refine Or.inr ⟨i,by omega,?_⟩
          simpa [Nat.add_assoc,Nat.add_comm 1 i] using hp

/-- Universal indexed scan. -/
def allIdx (test : Complexity.Word → Complexity.Word) : Complexity.Word → Complexity.Word :=
  idxScan (· && ·) true test
/-- Existential indexed scan. -/
def anyIdx (test : Complexity.Word → Complexity.Word) : Complexity.Word → Complexity.Word :=
  idxScan (· || ·) false test

theorem allIdx_polyTime (test : Complexity.Word → Complexity.Word) (ht : PolyTime test) :
    PolyTime (allIdx test) := idxScan_polyTime _ _ test ht
theorem anyIdx_polyTime (test : Complexity.Word → Complexity.Word) (ht : PolyTime test) :
    PolyTime (anyIdx test) := idxScan_polyTime _ _ test ht

theorem allIdx_spec (test : Complexity.Word → Complexity.Word) (ctx : Complexity.Word) (k : Nat)
    (xs : List Complexity.Word) :
    (allIdx test (pairWords (pairWords ctx (unary k)) (encodeList xs))).headD false=true ↔
      ∀i, i<xs.length →
        (test (pairWords ctx (pairWords (unary (k+i)) (xs.getD i [])))).headD false=true := by
  rw [allIdx,idxScan_spec,List.headD_cons,idxFold_and]
  simp

theorem anyIdx_spec (test : Complexity.Word → Complexity.Word) (ctx : Complexity.Word) (k : Nat)
    (xs : List Complexity.Word) :
    (anyIdx test (pairWords (pairWords ctx (unary k)) (encodeList xs))).headD false=true ↔
      ∃i, i<xs.length ∧
        (test (pairWords ctx (pairWords (unary (k+i)) (xs.getD i [])))).headD false=true := by
  rw [anyIdx,idxScan_spec,List.headD_cons,idxFold_or]
  simp

theorem idxScan_singleton (op : Bool → Bool → Bool) (start : Bool)
    (test : Complexity.Word → Complexity.Word) (ctx : Complexity.Word) (k : Nat)
    (xs : List Complexity.Word) :
    idxScan op start test (pairWords (pairWords ctx (unary k)) (encodeList xs))=
      [(idxScan op start test (pairWords (pairWords ctx (unary k)) (encodeList xs))).headD false] := by
  rw [idxScan_spec]
  rfl

/-! ### Counting with context -/

def countStep (test : Complexity.Word → Complexity.Word) : Complexity.Word → Complexity.Word :=
  pairWith (fun w => firstWord (firstWord w))
    (condWord (fun w => test (pairWith (fun w => firstWord (firstWord w)) secondWord w))
      (fun w => appendWord (pairWith (fun w => secondWord (firstWord w)) (constWord [true]) w))
      (fun w => secondWord (firstWord w)))

theorem countStep_pair (test : Complexity.Word → Complexity.Word) (ctx u x : Complexity.Word) :
    countStep test (pairWords (pairWords ctx u) x)=
      pairWords ctx (if (test (pairWords ctx x)).headD false then u++[true] else u) := by
  simp [countStep,pairWith,condWord_spec,constWord]

theorem countStep_polyTime (test : Complexity.Word → Complexity.Word) (ht : PolyTime test) :
    PolyTime (countStep test) :=
  pairWith_polyTime _ _ (firstWord_polyTime.comp firstWord_polyTime)
    (condWord_polyTime _ _ _
      (polyTime_comp (g:=test) ht
        (pairWith_polyTime _ _ (firstWord_polyTime.comp firstWord_polyTime) secondWord_polyTime))
      (polyTime_comp (g:=appendWord) appendWord_polyTime
        (pairWith_polyTime _ _ (secondWord_polyTime.comp firstWord_polyTime) (constWord_polyTime _)))
      (secondWord_polyTime.comp firstWord_polyTime))

theorem countStep_growth (test : Complexity.Word → Complexity.Word) (acc x : Complexity.Word) :
    (countStep test (pairWords acc x)).length≤acc.length+0*x.length+2 := by
  have hr := repair_length acc
  simp only [countStep,pairWith,firstWord_pair,condWord_spec] at hr ⊢
  rw [Complexity.pairWords_length] at hr
  split
  · simp only [appendWord_pair,constWord,Complexity.pairWords_length,
      List.length_append,List.length_cons,List.length_nil] at hr ⊢
    omega
  · simp only [Complexity.pairWords_length] at hr ⊢
    omega

theorem foldl_countStep (test : Complexity.Word → Complexity.Word) (ctx : Complexity.Word)
    (xs : List Complexity.Word) (k : Nat) :
    xs.foldl (fun a x => countStep test (pairWords a x)) (pairWords ctx (unary k))=
      pairWords ctx (unary (k+xs.countP (fun x => (test (pairWords ctx x)).headD false))) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,countStep_pair,List.countP_cons]
    by_cases h : (test (pairWords ctx x)).headD false=true
    · simp only [h,↓reduceIte]
      rw [unary_succ,ih (k+1)]
      congr 2
      omega
    · simp only [h,↓reduceIte,Bool.false_eq_true]
      rw [ih k,Nat.add_zero]

/-- Input `pairWords ctx (encodeList xs)`; output the unary count of accepted elements. -/
def countWith (test : Complexity.Word → Complexity.Word) (w : Complexity.Word) : Complexity.Word :=
  secondWord (foldWord (countStep test) (pairWith (pairWith firstWord (constWord [])) secondWord w))

theorem countWith_spec (test : Complexity.Word → Complexity.Word) (ctx : Complexity.Word)
    (xs : List Complexity.Word) :
    countWith test (pairWords ctx (encodeList xs))=
      unary (xs.countP (fun x => (test (pairWords ctx x)).headD false)) := by
  have h := foldl_countStep test ctx xs 0
  simp only [Nat.zero_add] at h
  simp only [countWith,pairWith,firstWord_pair,secondWord_pair,constWord,foldWord_spec]
  change secondWord (List.foldl (fun a x => countStep test (pairWords a x)) (pairWords ctx (unary 0)) xs)=_
  rw [h,secondWord_pair]

theorem countWith_polyTime (test : Complexity.Word → Complexity.Word) (ht : PolyTime test) :
    PolyTime (countWith test) := by
  have hfold := foldWord_polyTime (countStep test) (countStep_polyTime test ht) 0 2
    (countStep_growth test)
  exact polyTime_comp (g:=secondWord) secondWord_polyTime
    (polyTime_comp (g:=foldWord (countStep test)) hfold
      (pairWith_polyTime _ _ (pairWith_polyTime _ _ firstWord_polyTime (constWord_polyTime _))
        secondWord_polyTime))

/-- The bit `[w.length = 3]`, by two and three registered tail removals. -/
def lengthThree (w : Complexity.Word) : Complexity.Word :=
  combine (fun a b => a && !b)
    (fun w => nonemptyWord (RegisteredWordViews.tailWord (RegisteredWordViews.tailWord w)))
    (fun w => nonemptyWord (RegisteredWordViews.tailWord (RegisteredWordViews.tailWord
      (RegisteredWordViews.tailWord w)))) w

theorem lengthThree_spec (w : Complexity.Word) : lengthThree w=[decide (w.length=3)] := by
  simp only [lengthThree,combine_spec,nonemptyWord_spec,RegisteredWordViews.tailWord]
  rcases w with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,w⟩⟩⟩⟩ <;> simp

theorem lengthThree_polyTime : PolyTime lengthThree := by
  have t := RegisteredWordViews.tailWord_polyTime
  exact combine_polyTime _ _ _
    (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime (t.comp t))
    (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime (t.comp (t.comp t)))

/-! ### First accepted element -/

def fdCtx (w : Complexity.Word) := firstWord (firstWord w)
def fdFlag (w : Complexity.Word) := firstWord (secondWord (firstWord w))
def fdVal (w : Complexity.Word) := secondWord (secondWord (firstWord w))
def fdTest (test : Complexity.Word → Complexity.Word) (w : Complexity.Word) :=
  test (pairWith fdCtx secondWord w)

def findStep (test : Complexity.Word → Complexity.Word) : Complexity.Word → Complexity.Word :=
  pairWith fdCtx
    (pairWith (combine (· || ·) fdFlag (fdTest test))
      (condWord (combine (fun a b => !a && b) fdFlag (fdTest test)) secondWord fdVal))

theorem findStep_pair (test : Complexity.Word → Complexity.Word) (ctx f v x : Complexity.Word) :
    findStep test (pairWords (pairWords ctx (pairWords f v)) x)=
      pairWords ctx (pairWords [f.headD false || (test (pairWords ctx x)).headD false]
        (if (!f.headD false && (test (pairWords ctx x)).headD false) then x else v)) := by
  simp [findStep,fdCtx,fdFlag,fdVal,fdTest,pairWith,combine_spec,condWord_spec]

theorem findStep_polyTime (test : Complexity.Word → Complexity.Word) (ht : PolyTime test) :
    PolyTime (findStep test) := by
  have hc : PolyTime fdCtx := firstWord_polyTime.comp firstWord_polyTime
  have hf : PolyTime fdFlag :=
    polyTime_comp (g:=fun v => firstWord (secondWord v)) (firstWord_polyTime.comp secondWord_polyTime)
      firstWord_polyTime
  have hv : PolyTime fdVal :=
    polyTime_comp (g:=fun v => secondWord (secondWord v)) (secondWord_polyTime.comp secondWord_polyTime)
      firstWord_polyTime
  have ht' : PolyTime (fdTest test) :=
    polyTime_comp (g:=test) ht (pairWith_polyTime _ _ hc secondWord_polyTime)
  exact pairWith_polyTime _ _ hc
    (pairWith_polyTime _ _ (combine_polyTime _ _ _ hf ht')
      (condWord_polyTime _ _ _ (combine_polyTime _ _ _ hf ht') secondWord_polyTime hv))

theorem findStep_growth (test : Complexity.Word → Complexity.Word) (acc x : Complexity.Word) :
    (findStep test (pairWords acc x)).length≤acc.length+1*x.length+4 := by
  have hr := repair_length acc
  have hr2 := repair_length (secondWord acc)
  have hc := condWord_length (combine (fun a b => !a && b) fdFlag (fdTest test)) secondWord fdVal
    (pairWords acc x)
  simp only [findStep,pairWith,fdCtx,fdVal,firstWord_pair,secondWord_pair,combine_spec,
    Complexity.pairWords_length,List.length_cons,List.length_nil] at hr hr2 hc ⊢
  have hm : max x.length (secondWord (secondWord acc)).length≤
      x.length+(secondWord (secondWord acc)).length := by omega
  omega

/-- The meaning of a search state: still searching or already found. -/
def findResult (p : Complexity.Word → Bool) (v : Complexity.Word) (xs : List Complexity.Word) :
    Complexity.Word :=
  match xs.find? p with
  | none => pairWords [false] v
  | some x => pairWords [true] x

theorem foldl_findStep_found (test : Complexity.Word → Complexity.Word) (ctx : Complexity.Word)
    (xs : List Complexity.Word) (v : Complexity.Word) :
    xs.foldl (fun a x => findStep test (pairWords a x)) (pairWords ctx (pairWords [true] v))=
      pairWords ctx (pairWords [true] v) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,findStep_pair]
    simpa using ih

theorem foldl_findStep (test : Complexity.Word → Complexity.Word) (ctx : Complexity.Word)
    (xs : List Complexity.Word) (v : Complexity.Word) :
    xs.foldl (fun a x => findStep test (pairWords a x)) (pairWords ctx (pairWords [false] v))=
      pairWords ctx (findResult (fun x => (test (pairWords ctx x)).headD false) v xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,findStep_pair]
    cases h : (test (pairWords ctx x)).headD false
    · simp only [List.headD_cons,Bool.false_or,Bool.not_false,Bool.and_false,Bool.false_eq_true,
        ↓reduceIte]
      rw [ih]
      simp only [findResult,List.find?_cons,h]
    · simp only [List.headD_cons,Bool.false_or,Bool.not_false,Bool.and_self,↓reduceIte]
      rw [foldl_findStep_found]
      simp only [findResult,List.find?_cons,h]

/-- Input `pairWords ctx (encodeList xs)`; output `pairWords [true] x` for the
first accepted `x`, or `pairWords [false] []`. -/
def findWith (test : Complexity.Word → Complexity.Word) (w : Complexity.Word) : Complexity.Word :=
  secondWord (foldWord (findStep test)
    (pairWith (pairWith firstWord (constWord (pairWords [false] []))) secondWord w))

theorem findWith_spec (test : Complexity.Word → Complexity.Word) (ctx : Complexity.Word)
    (xs : List Complexity.Word) :
    findWith test (pairWords ctx (encodeList xs))=
      findResult (fun x => (test (pairWords ctx x)).headD false) [] xs := by
  simp only [findWith,pairWith,firstWord_pair,secondWord_pair,constWord,foldWord_spec]
  rw [foldl_findStep,secondWord_pair]

theorem findWith_polyTime (test : Complexity.Word → Complexity.Word) (ht : PolyTime test) :
    PolyTime (findWith test) := by
  have hfold := foldWord_polyTime (findStep test) (findStep_polyTime test ht) 1 4
    (findStep_growth test)
  exact polyTime_comp (g:=secondWord) secondWord_polyTime
    (polyTime_comp (g:=foldWord (findStep test)) hfold
      (pairWith_polyTime _ _ (pairWith_polyTime _ _ firstWord_polyTime (constWord_polyTime _))
        secondWord_polyTime))

/-! ### Pairwise checks over an encoded list -/

/-- Test of the outer scan: `pairWords list (pairWords (unary i) element)`
gives the scan of `rel` with the element against every later element. -/
def pairwiseTest (rel : Complexity.Word → Complexity.Word) (v : Complexity.Word) : Complexity.Word :=
  allWith rel (pairWith (fun v => secondWord (secondWord v))
    (fun v => dropWord (pairWith firstWord
      (fun v => appendWord (pairWith (fun v => firstWord (secondWord v)) (constWord [true]) v)) v)) v)

theorem pairwiseTest_polyTime (rel : Complexity.Word → Complexity.Word) (hr : PolyTime rel) :
    PolyTime (pairwiseTest rel) :=
  polyTime_comp (g:=allWith rel) (allWith_polyTime rel hr)
    (pairWith_polyTime _ _ (secondWord_polyTime.comp secondWord_polyTime)
      (polyTime_comp (g:=dropWord) dropWord_polyTime
        (pairWith_polyTime _ _ firstWord_polyTime
          (polyTime_comp (g:=appendWord) appendWord_polyTime
            (pairWith_polyTime _ _ (firstWord_polyTime.comp secondWord_polyTime) (constWord_polyTime _))))))

/-- Input `encodeList xs`; output the pairwise bit. -/
def pairwiseWord (rel : Complexity.Word → Complexity.Word) (w : Complexity.Word) : Complexity.Word :=
  allIdx (pairwiseTest rel) (pairWith (pairWith (fun w => w) (constWord [])) (fun w => w) w)

theorem pairwiseWord_polyTime (rel : Complexity.Word → Complexity.Word) (hr : PolyTime rel) :
    PolyTime (pairwiseWord rel) :=
  polyTime_comp (g:=allIdx (pairwiseTest rel)) (allIdx_polyTime _ (pairwiseTest_polyTime rel hr))
    (pairWith_polyTime _ _ (pairWith_polyTime _ _ polyTime_id (constWord_polyTime _)) polyTime_id)

theorem pairwise_iff_drop {α : Type} (r : α → α → Prop) (d : α) :
    ∀(xs : List α), xs.Pairwise r ↔ ∀i, i<xs.length → ∀y, y∈xs.drop (i+1) → r (xs.getD i d) y := by
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons,ih]
    constructor
    · rintro ⟨hx,hall⟩ i hi y hy
      cases i with
      | zero => simpa using hx y (by simpa using hy)
      | succ i =>
        have := hall i (by simpa using hi) y (by simpa using hy)
        simpa using this
    · intro h
      refine ⟨fun y hy => by simpa using h 0 (by simp) y (by simpa using hy),?_⟩
      intro i hi y hy
      have := h (i+1) (by simpa using hi) y (by simpa using hy)
      simpa using this

theorem pairwiseWord_spec (rel : Complexity.Word → Complexity.Word) (xs : List Complexity.Word) :
    (pairwiseWord rel (encodeList xs)).headD false=true ↔
      xs.Pairwise (fun x y => (rel (pairWords x y)).headD false=true) := by
  have h0 : ([] : Complexity.Word)=unary 0 := rfl
  simp only [pairwiseWord,pairWith,constWord]
  rw [h0,allIdx_spec,pairwise_iff_drop _ []]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro _
  simp only [pairwiseTest,pairWith,firstWord_pair,secondWord_pair,appendWord_pair,constWord,
    Nat.zero_add,unary_succ,dropWord_spec,unary_length,allWith_spec]
  simp

/-! ### Elementwise representation of lists -/

/-- Elementwise representation of a list of values by a list of words. -/
inductive RepList {α : Type} (Rep : Complexity.Word → α → Prop) :
    List Complexity.Word → List α → Prop where
  | nil : RepList Rep [] []
  | cons {w : Complexity.Word} {ws : List Complexity.Word} {a : α} {as : List α} :
      Rep w a → RepList Rep ws as → RepList Rep (w::ws) (a::as)

theorem RepList.length_eq {α : Type} {Rep : Complexity.Word → α → Prop} {ws : List Complexity.Word}
    {as : List α} (h : RepList Rep ws as) : ws.length=as.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem RepList.getD {α : Type} {Rep : Complexity.Word → α → Prop} {ws : List Complexity.Word}
    {as : List α} (h : RepList Rep ws as) (d : α) :
    ∀(i : Nat), i<as.length → Rep (ws.getD i []) (as.getD i d) := by
  induction h with
  | nil => intro i hi; simp at hi
  | cons hp _ ih =>
    intro i hi
    cases i with
    | zero => simpa using hp
    | succ i => simpa using ih i (by simpa using hi)

theorem RepList.drop {α : Type} {Rep : Complexity.Word → α → Prop} {ws : List Complexity.Word}
    {as : List α} (h : RepList Rep ws as) : ∀(k : Nat), RepList Rep (ws.drop k) (as.drop k) := by
  induction h with
  | nil => intro k; simpa using RepList.nil
  | cons hp hrest ih =>
    intro k
    cases k with
    | zero => simpa using RepList.cons hp hrest
    | succ k => simpa using ih k

theorem RepList.all_iff {α : Type} {Rep : Complexity.Word → α → Prop} {ws : List Complexity.Word}
    {as : List α} (h : RepList Rep ws as) (P : Complexity.Word → Prop) (Q : α → Prop)
    (hPQ : ∀w a, Rep w a → (P w ↔ Q a)) : (∀w, w∈ws → P w) ↔ ∀a, a∈as → Q a := by
  induction h with
  | nil => simp
  | cons hp _ ih =>
    simp only [List.mem_cons,forall_eq_or_imp]
    rw [hPQ _ _ hp,ih]

theorem RepList.any_iff {α : Type} {Rep : Complexity.Word → α → Prop} {ws : List Complexity.Word}
    {as : List α} (h : RepList Rep ws as) (P : Complexity.Word → Prop) (Q : α → Prop)
    (hPQ : ∀w a, Rep w a → (P w ↔ Q a)) : (∃w, w∈ws ∧ P w) ↔ ∃a, a∈as ∧ Q a := by
  induction h with
  | nil => simp
  | cons hp _ ih =>
    simp only [List.mem_cons,exists_eq_or_imp]
    rw [hPQ _ _ hp,ih]

theorem RepList.pairwise_iff {α : Type} {Rep : Complexity.Word → α → Prop}
    {ws : List Complexity.Word} {as : List α} (h : RepList Rep ws as)
    (P : Complexity.Word → Complexity.Word → Prop) (Q : α → α → Prop)
    (hPQ : ∀w a w' a', Rep w a → Rep w' a' → (P w w' ↔ Q a a')) :
    ws.Pairwise P ↔ as.Pairwise Q := by
  induction h with
  | nil => simp
  | cons hp hrest ih =>
    rw [List.pairwise_cons,List.pairwise_cons,ih]
    rw [hrest.all_iff _ _ (fun w a hw => hPQ _ _ w a hp hw)]

theorem RepList.countP_eq {α : Type} {Rep : Complexity.Word → α → Prop}
    {ws : List Complexity.Word} {as : List α} (h : RepList Rep ws as)
    (P : Complexity.Word → Bool) (Q : α → Bool) (hPQ : ∀w a, Rep w a → P w=Q a) :
    ws.countP P=as.countP Q := by
  induction h with
  | nil => rfl
  | cons hp _ ih => rw [List.countP_cons,List.countP_cons,ih,hPQ _ _ hp]

/-- The two `find?` results agree up to representation. -/
def FindRel {α : Type} (Rep : Complexity.Word → α → Prop) :
    Option Complexity.Word → Option α → Prop
  | none, none => True
  | some w, some a => Rep w a
  | _, _ => False

theorem RepList.find_rel {α : Type} {Rep : Complexity.Word → α → Prop}
    {ws : List Complexity.Word} {as : List α} (h : RepList Rep ws as)
    (P : Complexity.Word → Bool) (Q : α → Bool) (hPQ : ∀w a, Rep w a → P w=Q a) :
    FindRel Rep (ws.find? P) (as.find? Q) := by
  induction h with
  | nil => simp [FindRel]
  | @cons w ws a as hp _ ih =>
    rw [List.find?_cons,List.find?_cons,hPQ _ _ hp]
    cases Q a
    · simpa using ih
    · simpa [FindRel] using hp

/-! ### Equality of ordered lists with the same members -/

theorem eq_of_pairwise_mem {α : Type} (r : α → α → Prop) (hirr : ∀a, ¬r a a)
    (hasym : ∀a b, r a b → ¬r b a) :
    ∀(l₁ l₂ : List α), l₁.Pairwise r → l₂.Pairwise r → (∀x, x∈l₁ ↔ x∈l₂) → l₁=l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ hm
    cases l₂ with
    | nil => rfl
    | cons b l₂ => exact absurd ((hm b).mpr (List.mem_cons_self ..)) (by simp)
  | cons a l₁ ih =>
    intro l₂ h₁ h₂ hm
    cases l₂ with
    | nil => exact absurd ((hm a).mp (List.mem_cons_self ..)) (by simp)
    | cons b l₂ =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a=b := by
        have hb := (hm b).mpr (List.mem_cons_self ..)
        have ha := (hm a).mp (List.mem_cons_self ..)
        rcases List.mem_cons.mp hb with hb | hb
        · exact hb.symm
        · rcases List.mem_cons.mp ha with ha | ha
          · exact ha
          · exact absurd (h₂.1 a ha) (hasym a b (h₁.1 b hb))
      subst hab
      congr 1
      apply ih l₂ h₁.2 h₂.2
      intro x
      constructor
      · intro hx
        rcases List.mem_cons.mp ((hm x).mp (List.mem_cons_of_mem _ hx)) with he | he
        · subst he; exact absurd (h₁.1 x hx) (hirr x)
        · exact he
      · intro hx
        rcases List.mem_cons.mp ((hm x).mpr (List.mem_cons_of_mem _ hx)) with he | he
        · subst he; exact absurd (h₂.1 x hx) (hirr x)
        · exact he

end ConvexUnfolding.SectionG.HullScanTools
