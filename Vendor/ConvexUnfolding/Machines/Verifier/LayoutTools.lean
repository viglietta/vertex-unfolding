module

public import ConvexUnfolding.Machines.Verifier.PairOverlap

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Generic registered tools for the layout stage

Proved here, all on every input word where a time statement is made:

* `consTrue`: prepend one `true` cell (unary counter increment); `PolyTime`.
* `encodeList_append` and `snocW`: appending one entry to an encoded list is
  a registered concatenation; `snocW_spec`, `snocW_polyTime`.
* `allIdxW`: a registered universal scan that supplies each element together
  with the fixed context and its unary position counter
  `List.replicate i true`; `allIdxW_spec` (against the list function `idxAll`),
  `idxAll_range` (as a `List.range` conjunction) and `allIdxW_polyTime`
  (registered left fold with an all-input additive growth bound).
* `ctxIterate_polyTime`: bounded iteration of a step that copies the first
  component of its state and changes the second by at most
  `k * |context| + d` cells is registered polynomial time on every input.
* `eqW`: registered exact equality bit of two represented rationals.
* `ctrLess`: registered strict order of two unary counters.

No geometric statement is made here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionG.LayoutTools

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.SignedRationalField
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionF.SupportingPlaneProgram
open ConvexUnfolding.SectionG.PairOverlap

/-! ### Unary counters -/

def consTrue : Prog := fun w => appendWord (pairWords [true] w)

theorem consTrue_spec (w : Complexity.Word) : consTrue w=true::w := by
  simp [consTrue]

theorem consTrue_polyTime : PolyTime consTrue := by
  have h := polyTime_comp (g:=appendWord) appendWord_polyTime
    (pairWith_polyTime (constWord [true]) (fun w => w) (constWord_polyTime _) polyTime_id)
  exact polyTime_congr (fun w => rfl) h

theorem value_replicate_true (i : Nat) : value (List.replicate i true)+1=2^i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ, value, Nat.pow_succ]
    have hb : bit true=1 := rfl
    rw [hb]
    omega

theorem replicate_true_lt (i j : Nat) :
    value (List.replicate i true)<value (List.replicate j true) ↔ i<j := by
  have hi := value_replicate_true i
  have hj := value_replicate_true j
  constructor
  · intro h
    have : 2^i<2^j := by omega
    exact (Nat.pow_lt_pow_iff_right (by decide)).mp this
  · intro h
    have : 2^i<2^j := Nat.pow_lt_pow_right (by decide) h
    omega

theorem decide_iff_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    decide p=decide q := by
  by_cases hp : p
  · simp [hp, h.mp hp]
  · have hq : ¬q := fun hq => hp (h.mpr hq)
    simp [hp, hq]

/-- Strict order bit of two unary counters given by programs. -/
def ctrLess (f g : Prog) : Prog := lessOf f g

theorem ctrLess_polyTime (f g : Prog) (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (ctrLess f g) := lessOf_polyTime f g hf hg

theorem ctrLess_spec (f g : Prog) (w : Complexity.Word) (i j : Nat)
    (hf : f w=List.replicate i true) (hg : g w=List.replicate j true) :
    ctrLess f g w=[decide (i<j)] := by
  rw [ctrLess, lessOf_spec, hf, hg]
  exact congrArg (fun b => [b]) (decide_iff_congr (replicate_true_lt i j))

/-- Equality bit of two unary counters. -/
def ctrEq (f g : Prog) : Prog := combine (fun a b => !a && !b) (ctrLess f g) (ctrLess g f)

theorem ctrEq_polyTime (f g : Prog) (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (ctrEq f g) :=
  combine_polyTime _ _ _ (ctrLess_polyTime f g hf hg) (ctrLess_polyTime g f hg hf)

theorem ctrEq_spec (f g : Prog) (w : Complexity.Word) (i j : Nat)
    (hf : f w=List.replicate i true) (hg : g w=List.replicate j true) :
    ctrEq f g w=[decide (i=j)] := by
  rw [ctrEq, combine_spec, ctrLess_spec f g w i j hf hg, ctrLess_spec g f w j i hg hf]
  by_cases h : i=j
  · subst h; simp
  · by_cases h' : i<j
    · simp [h, h']
    · have : j<i := by omega
      simp [h, h', this]

/-! ### Appending to an encoded list -/

theorem encodeList_append (xs ys : List Complexity.Word) :
    encodeList (xs++ys)=encodeList xs++encodeList ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [encodeList, ih, pairWords]

/-- On `pairWords list y`: the list with `y` appended. -/
def snocW : Prog := fun w => appendWord (pairWords (firstWord w) (pairWords (secondWord w) []))

theorem snocW_spec (xs : List Complexity.Word) (y : Complexity.Word) :
    snocW (pairWords (encodeList xs) y)=encodeList (xs++[y]) := by
  simp [snocW, encodeList_append, encodeList]

theorem snocW_polyTime : PolyTime snocW := by
  have h := polyTime_comp (g:=appendWord) appendWord_polyTime
    (pairWith_polyTime firstWord (pairWith secondWord RegisteredBooleanWords.emptyWord)
      firstWord_polyTime (pairWith_polyTime _ _ secondWord_polyTime
        RegisteredBooleanWords.emptyWord_polyTime))
  exact polyTime_congr (fun w => rfl) h

theorem snocW_length (w : Complexity.Word) :
    (snocW w).length≤(firstWord w).length+2*(secondWord w).length+1 := by
  simp only [snocW, appendWord_pair, List.length_append, Complexity.pairWords_length,
    List.length_nil]
  omega

/-! ### Length of the two components of any word -/

theorem pair_measure (w : Complexity.Word) :
    2*(firstWord w).length+(secondWord w).length≤w.length := by
  cases h : StackPair.decodePair w with
  | none => simp [(projections_malformed w h).1, (projections_malformed w h).2]
  | some p =>
    rcases p with ⟨x, y⟩
    have hw := (StackPair.decodePair_eq_some_iff w x y).mp h
    subst hw
    rw [firstWord_pair, secondWord_pair, Complexity.pairWords_length]
    omega

/-! ### Universal scan with context and unary position counter -/

/-- Accumulator `pairWords (pairWords ctx counter) [bit]`; the test receives
`pairWords (pairWords ctx counter) element`. -/
def idxStep (test : Prog) : Prog :=
  pairWith
    (pairWith (fun v => firstWord (firstWord (firstWord v)))
      (fun v => consTrue (secondWord (firstWord (firstWord v)))))
    (combine (· && ·) (fun v => secondWord (firstWord v))
      (fun v => test (pairWords (firstWord (firstWord v)) (secondWord v))))

theorem idxStep_pair (test : Prog) (ctx c x : Complexity.Word) (b : Bool) :
    idxStep test (pairWords (pairWords (pairWords ctx c) [b]) x)=
      pairWords (pairWords ctx (true::c))
        [b && (test (pairWords (pairWords ctx c) x)).headD false] := by
  simp [idxStep, pairWith, combine_spec, consTrue_spec]

theorem idxStep_polyTime (test : Prog) (ht : PolyTime test) : PolyTime (idxStep test) :=
  pairWith_polyTime _ _
    (pairWith_polyTime _ _
      (firstWord_polyTime.comp (firstWord_polyTime.comp firstWord_polyTime))
      (polyTime_comp (g:=consTrue) consTrue_polyTime
        (secondWord_polyTime.comp (firstWord_polyTime.comp firstWord_polyTime))))
    (combine_polyTime _ _ _ (secondWord_polyTime.comp firstWord_polyTime)
      (polyTime_comp (g:=test) ht
        (pairWith_polyTime _ _ (firstWord_polyTime.comp firstWord_polyTime) secondWord_polyTime)))

theorem idxStep_growth (test : Prog) (acc x : Complexity.Word) :
    (idxStep test (pairWords acc x)).length≤acc.length+0*x.length+6 := by
  have h1 := pair_measure acc
  have h2 := pair_measure (firstWord acc)
  simp only [idxStep, pairWith, firstWord_pair, secondWord_pair, combine_spec, consTrue_spec,
    Complexity.pairWords_length, List.length_cons, List.length_nil]
  omega

/-- The list meaning of the indexed scan. -/
def idxAll (test : Prog) (ctx : Complexity.Word) : Nat → List Complexity.Word → Bool
  | _, [] => true
  | k, x::xs => (test (pairWords (pairWords ctx (List.replicate k true)) x)).headD false &&
      idxAll test ctx (k+1) xs

def allIdxW (test : Prog) (w : Complexity.Word) : Complexity.Word :=
  secondWord (foldWord (idxStep test)
    (pairWords (pairWords (pairWords (firstWord w) []) [true]) (secondWord w)))

theorem idx_foldl (test : Prog) (ctx : Complexity.Word) (xs : List Complexity.Word) :
    ∀ (k : Nat) (b : Bool),
      xs.foldl (fun a x => idxStep test (pairWords a x))
          (pairWords (pairWords ctx (List.replicate k true)) [b])=
        pairWords (pairWords ctx (List.replicate (k+xs.length) true)) [b && idxAll test ctx k xs] := by
  induction xs with
  | nil => intro k b; simp [idxAll]
  | cons x xs ih =>
    intro k b
    rw [List.foldl_cons, idxStep_pair, ← List.replicate_succ, ih (k+1)]
    simp only [idxAll, List.length_cons, Bool.and_assoc]
    congr 3
    omega

theorem allIdxW_spec (test : Prog) (ctx : Complexity.Word) (xs : List Complexity.Word) :
    allIdxW test (pairWords ctx (encodeList xs))=[idxAll test ctx 0 xs] := by
  have h := idx_foldl test ctx xs 0 true
  simp only [List.replicate_zero] at h
  simp only [allIdxW, firstWord_pair, secondWord_pair, foldWord_spec, h, Bool.true_and]

theorem allIdxW_polyTime (test : Prog) (ht : PolyTime test) : PolyTime (allIdxW test) := by
  have hfold := foldWord_polyTime (idxStep test) (idxStep_polyTime test ht) 0 6
    (idxStep_growth test)
  have hinit : PolyTime (fun w => pairWords (pairWords (pairWords (firstWord w) []) [true])
      (secondWord w)) :=
    pairWith_polyTime _ _
      (pairWith_polyTime _ _
        (pairWith_polyTime _ _ firstWord_polyTime RegisteredBooleanWords.emptyWord_polyTime)
        (constWord_polyTime [true]))
      secondWord_polyTime
  exact polyTime_comp (g:=secondWord) secondWord_polyTime
    (polyTime_comp (g:=foldWord (idxStep test)) hfold hinit)

theorem range_succ_all (n : Nat) (f : Nat → Bool) :
    (List.range (n+1)).all f=(f 0 && (List.range n).all (fun i => f (i+1))) := by
  rw [List.range_succ_eq_map, List.all_cons, List.all_map]
  rfl

/-- The indexed scan as a conjunction over positions. -/
theorem idxAll_range (test : Prog) (ctx : Complexity.Word) (xs : List Complexity.Word) :
    ∀ k, idxAll test ctx k xs=(List.range xs.length).all (fun i =>
      (test (pairWords (pairWords ctx (List.replicate (k+i) true)) (xs.getD i []))).headD false) := by
  induction xs with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    rw [idxAll, ih (k+1), List.length_cons, range_succ_all]
    have hk : ∀ i, k+1+i=k+(i+1) := by intro i; omega
    simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ, hk]

theorem range_all_congr (n : Nat) (f g : Nat → Bool) (h : ∀ i, i<n → f i=g i) :
    (List.range n).all f=(List.range n).all g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [range_succ_all, range_succ_all, h 0 (by omega),
      ih (fun i => f (i+1)) (fun i => g (i+1)) (fun i hi => h (i+1) (by omega))]

/-! ### Elementwise lookup through `Rel2` -/

theorem Rel2.length_eq {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : Rel2 R xs ys) : xs.length=ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Rel2.getD {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : Rel2 R xs ys) (dx : α) (dy : β) :
    ∀ i, i<xs.length → R (xs.getD i dx) (ys.getD i dy) := by
  induction h with
  | nil => intro i hi; simp at hi
  | cons hxy _ ih =>
    intro i hi
    cases i with
    | zero => simpa using hxy
    | succ i => simpa using ih i (by simpa using hi)

theorem Rel2.snoc {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} {x : α} {y : β}
    (h : Rel2 R xs ys) (hxy : R x y) : Rel2 R (xs++[x]) (ys++[y]) :=
  Rel2.append h (Rel2.cons hxy Rel2.nil)

/-! ### Exact equality of represented rationals -/

def eqW (f g : Prog) : Prog := combine (fun a b => !a && !b)
  (fun w => SignedRationalComparison.comparisonWord (pairWith f g w))
  (fun w => SignedRationalComparison.comparisonWord (pairWith g f w))

theorem eqW_polyTime (f g : Prog) (hf : PolyTime f) (hg : PolyTime g) : PolyTime (eqW f g) :=
  combine_polyTime _ _ _
    (polyTime_comp (g:=SignedRationalComparison.comparisonWord)
      SignedRationalComparison.comparisonWord_polyTime (pairWith_polyTime f g hf hg))
    (polyTime_comp (g:=SignedRationalComparison.comparisonWord)
      SignedRationalComparison.comparisonWord_polyTime (pairWith_polyTime g f hg hf))

theorem eqW_spec {f g : Prog} {w : Complexity.Word} {p q : Rat}
    (hf : Represents (f w) p) (hg : Represents (g w) q) : eqW f g w=[decide (p=q)] := by
  rw [eqW, combine_spec]
  simp only [pairWith, Represents.less hf hg, Represents.less hg hf, List.headD_cons]
  by_cases h : p=q
  · subst h; simp [Rat.lt_irrefl]
  · rcases Rat.le_total (a:=p) (b:=q) with h1 | h1
    · have hl : p<q := Rat.lt_of_le_of_ne h1 h
      have hn : ¬q<p := Rat.not_lt.mpr h1
      simp [hl, hn, h]
    · have hl : q<p := Rat.lt_of_le_of_ne h1 (Ne.symm h)
      have hn : ¬p<q := Rat.not_lt.mpr h1
      simp [hl, hn, h]

/-! ### Bounded iteration of context-copying steps -/

/-- The new state keeps the first component and replaces the second by `g` of the
whole state. -/
def ctxStep (g : Prog) : Prog := pairWith firstWord g

theorem ctxStep_first (g : Prog) (a : Complexity.Word) : firstWord (ctxStep g a)=firstWord a := by
  simp [ctxStep, pairWith]

theorem ctxStep_second (g : Prog) (a : Complexity.Word) : secondWord (ctxStep g a)=g a := by
  simp [ctxStep, pairWith]

theorem iter_ctx_first (g : Prog) : ∀ (i : Nat) (a : Complexity.Word),
    firstWord (iter (ctxStep g) i a)=firstWord a := by
  intro i
  induction i with
  | zero => intro a; rfl
  | succ i ih => intro a; rw [iter_succ_outer, ctxStep_first, ih]

theorem iter_ctx_bound (g : Prog) (k d : Nat)
    (hg : ∀ a, (g a).length≤(secondWord a).length+k*(firstWord a).length+d) :
    ∀ (i : Nat) (a : Complexity.Word),
      (secondWord (iter (ctxStep g) i a)).length≤(secondWord a).length+i*(k*(firstWord a).length+d) := by
  intro i
  induction i with
  | zero => intro a; simp
  | succ i ih =>
    intro a
    rw [iter_succ_outer, ctxStep_second]
    have h1 := hg (iter (ctxStep g) i a)
    rw [iter_ctx_first] at h1
    have h2 := ih a
    rw [Nat.succ_mul]
    omega

theorem ctxStep_length (g : Prog) (a : Complexity.Word) :
    (ctxStep g a).length=2*(firstWord a).length+1+(g a).length := by
  simp [ctxStep, pairWith, Complexity.pairWords_length]

theorem iter_ctx_length (g : Prog) (k d : Nat)
    (hg : ∀ a, (g a).length≤(secondWord a).length+k*(firstWord a).length+d) (i : Nat)
    (a : Complexity.Word) :
    (iter (ctxStep g) i a).length≤3*a.length+1+i*(k*a.length+d) := by
  cases i with
  | zero => simp; omega
  | succ i =>
    rw [iter_succ_outer, ctxStep_length, iter_ctx_first]
    have hb := iter_ctx_bound g k d hg i a
    have h1 := hg (iter (ctxStep g) i a)
    rw [iter_ctx_first] at h1
    have hp := projections_length a
    have hk : k*(firstWord a).length≤k*a.length := Nat.mul_le_mul_left _ (by omega)
    have hi : i*(k*(firstWord a).length+d)≤i*(k*a.length+d) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem ctxIterate_polyTime (g : Prog) (hgp : PolyTime g) (k d : Nat)
    (hg : ∀ a, (g a).length≤(secondWord a).length+k*(firstWord a).length+d) :
    PolyTime (iterateWord (ctxStep g)) := by
  apply iterateWord_polyTime (ctxStep g) (pairWith_polyTime _ _ firstWord_polyTime hgp)
    (fun L => 3*L+1+L*(k*L+d))
    ((((PolynomialBound.constant 3).mul PolynomialBound.identity).add
      (PolynomialBound.constant 1)).add
      (PolynomialBound.identity.mul (((PolynomialBound.constant k).mul
        PolynomialBound.identity).add (PolynomialBound.constant d))))
  intro L a b hlen i hi
  have h := iter_ctx_length g k d hg i a
  have h1 : k*a.length≤k*L := Nat.mul_le_mul_left _ (by omega)
  have h2 : i*(k*a.length+d)≤L*(k*L+d) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

end ConvexUnfolding.SectionG.LayoutTools
