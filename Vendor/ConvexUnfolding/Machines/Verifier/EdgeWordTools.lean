module

public import ConvexUnfolding.Machines.RegisteredListFold

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Generic registered word tools used by the edge, mesh and traversal
stages of the `acceptsPadded` verifier.

Proved here, on every input word:
* `encodeList_append`: concatenating encoded lists is concatenation of words, so
  appending one element to an encoded list is the registered `appendWord`.
* `dropCells`, `lenLE`, `lenEq`: registered unary comparison of the lengths of
  the two fields of a pair (bit values are ignored). A natural number below the
  input length is represented by any word of that length ("counter word"), the
  convention already used by `RegisteredListFold.nthWord`.
* `guardWord f B d`: run `f`, but return `d` whenever the output of `f` is longer
  than the bound word `B`. Its length is at most `max |B w| |d w|` on every input,
  and it equals `f w` whenever `|f w| ≤ |B w|`. This supplies all-input growth
  bounds for loop steps; the meaning theorems prove the guard passes on
  well-formed inputs.
* `foldWord_polyTime_ctx`: the registered fold is polynomial time when the step
  keeps the first field of its accumulator (a fixed context) and grows by at most
  `c*|x| + e*|context| + d` per element, on every input.

Nothing about the target language is asserted in this module.
-/

@[expose] public section
namespace ConvexUnfolding.SectionG.EdgeWordTools

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredListFold

set_option linter.unusedSimpArgs false

/-! ### Encoded lists and concatenation -/

theorem pairWords_append (a b c : Word) : pairWords a (b++c)=pairWords a b++c := by
  simp [pairWords]

theorem encodeList_append (xs ys : List Word) :
    encodeList (xs++ys)=encodeList xs++encodeList ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,encodeList,ih,pairWords_append]

theorem encodeList_snoc (xs : List Word) (v : Word) :
    encodeList (xs++[v])=encodeList xs++pairWords v [] := by
  rw [encodeList_append]; rfl

theorem encodeList_length_eq (xs : List Word) :
    (encodeList xs).length=(xs.map (fun x => 2*x.length+1)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [encodeList,Complexity.pairWords_length,ih,List.map_cons,List.sum_cons]

theorem pair_lengths (w : Word) : 2*(firstWord w).length+(secondWord w).length≤w.length := by
  cases h : StackPair.decodePair w with
  | none => simp [(projections_malformed w h).1,(projections_malformed w h).2]
  | some p =>
    rcases p with ⟨a,b⟩
    have hw := (StackPair.decodePair_eq_some_iff w a b).mp h
    subst w
    rw [firstWord_pair,secondWord_pair,Complexity.pairWords_length]
    omega

theorem firstWord_length_le (w : Word) : (firstWord w).length≤w.length := by
  have := pair_lengths w; omega

theorem secondWord_length_le (w : Word) : (secondWord w).length≤w.length := by
  have := pair_lengths w; omega

/-! ### Unary length comparison -/

/-- Drop one leading cell of the first field per cell of the second field. -/
def dropCells : Word → Word := iterateWord RegisteredWordViews.tailWord

theorem iter_tail (k : Nat) (a : Word) : iter RegisteredWordViews.tailWord k a=a.drop k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [iter_succ,ih]
    cases a <;> simp [RegisteredWordViews.tailWord]

theorem dropCells_pair (a b : Word) : dropCells (pairWords a b)=a.drop b.length := by
  rw [dropCells,iterateWord_pair,iter_tail]

theorem dropCells_polyTime : PolyTime dropCells :=
  iterateWord_polyTime_of_nonexpanding _ RegisteredWordViews.tailWord_polyTime (by
    intro a; simp [RegisteredWordViews.tailWord])

/-- `[|a| ≤ |b|]` on `pairWords a b`. -/
def lenLE : Word → Word :=
  combine (fun x _ => !x) (fun w => nonemptyWord (dropCells w)) RegisteredBooleanWords.emptyWord

theorem lenLE_pair (a b : Word) : lenLE (pairWords a b)=[decide (a.length≤b.length)] := by
  simp only [lenLE,combine_spec,nonemptyWord_spec,dropCells_pair]
  by_cases h : a.length≤b.length <;> simp [h,List.drop_eq_nil_iff]

theorem lenLE_polyTime : PolyTime lenLE :=
  combine_polyTime _ _ _ (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime dropCells_polyTime)
    RegisteredBooleanWords.emptyWord_polyTime

theorem lenLE_length (w : Word) : (lenLE w).length=1 := by
  simp [lenLE,combine_spec]

/-- `[|a| = |b|]` on `pairWords a b`. -/
def lenEq : Word → Word :=
  combine (· && ·) lenLE (fun w => lenLE (pairWith secondWord firstWord w))

theorem lenEq_pair (a b : Word) : lenEq (pairWords a b)=[decide (a.length=b.length)] := by
  simp only [lenEq,combine_spec,lenLE_pair,pairWith,firstWord_pair,secondWord_pair]
  by_cases h : a.length=b.length
  · simp [h]
  · by_cases h1 : a.length≤b.length <;> simp [h,h1] <;> omega

theorem lenEq_polyTime : PolyTime lenEq :=
  combine_polyTime _ _ _ lenLE_polyTime
    (polyTime_comp (g:=lenLE) lenLE_polyTime (pairWith_polyTime _ _ secondWord_polyTime firstWord_polyTime))

/-! ### Guarded steps -/

/-- Run `f`; fall back to `d` when the result is longer than the bound word `B`. -/
def guardWord (f B d : Word → Word) : Word → Word :=
  condWord (fun w => lenLE (pairWith f B w)) f d

theorem guardWord_polyTime (f B d : Word → Word) (hf : PolyTime f) (hB : PolyTime B)
    (hd : PolyTime d) : PolyTime (guardWord f B d) :=
  condWord_polyTime _ _ _ (polyTime_comp (g:=lenLE) lenLE_polyTime (pairWith_polyTime _ _ hf hB)) hf hd

theorem guardWord_length (f B d : Word → Word) (w : Word) :
    (guardWord f B d w).length≤max (B w).length (d w).length := by
  simp only [guardWord,condWord_spec,pairWith,lenLE_pair]
  by_cases h : (f w).length≤(B w).length
  · simp only [h,decide_true,List.headD_cons,ite_true]; exact Nat.le_trans h (Nat.le_max_left _ _)
  · simp only [h,decide_false,List.headD_cons,Bool.false_eq_true,ite_false]; exact Nat.le_max_right _ _

theorem guardWord_eq (f B d : Word → Word) (w : Word) (h : (f w).length≤(B w).length) :
    guardWord f B d w=f w := by
  simp [guardWord,condWord_spec,pairWith,lenLE_pair,h]

/-! ### Folds that carry a fixed context in the accumulator -/

/-- An auxiliary step used only inside the size proof: `g` while the context is
not longer than `F0`, projection otherwise. It is not a registered program. -/
def cappedStep (g : Word → Word) (F0 : Nat) (w : Word) : Word :=
  if (firstWord (firstWord w)).length≤F0 then g w else firstWord w

theorem step_capped (g : Word → Word) (F0 : Nat)
    (hctx : ∀acc x, firstWord (g (pairWords acc x))=firstWord acc) :
    ∀(k : Nat) (a : Word), (firstWord (firstWord a)).length≤F0 →
      iter (step g) k a=iter (step (cappedStep g F0)) k a ∧
        firstWord (firstWord (iter (step g) k a))=firstWord (firstWord a) := by
  intro k
  induction k with
  | zero => intro a _; rw [iter_zero,iter_zero]; exact ⟨rfl,rfl⟩
  | succ k ih =>
    intro a ha
    have hs : step g a=step (cappedStep g F0) a ∧
        firstWord (firstWord (step g a))=firstWord (firstWord a) := by
      rw [step_spec,step_spec]
      by_cases h : secondWord a=[]
      · simp [h]
      · simp only [h,ne_eq,not_false_eq_true,ite_true,firstWord_pair,hctx]
        refine ⟨?_,trivial⟩
        simp [cappedStep,firstWord_pair,ha]
    rw [iter_succ,iter_succ]
    obtain ⟨h1,h2⟩ := ih (step g a) (by rw [hs.2]; exact ha)
    rw [← hs.1]
    exact ⟨h1,by rw [h2,hs.2]⟩

theorem foldWord_polyTime_ctx (g : Word → Word) (hg : PolyTime g) (c e d : Nat)
    (hctx : ∀acc x, firstWord (g (pairWords acc x))=firstWord acc)
    (hgrow : ∀acc x, (g (pairWords acc x)).length≤
      acc.length+c*x.length+e*(firstWord acc).length+d) :
    PolyTime (foldWord g) := by
  have hiter : PolyTime (iterateWord (step g)) := by
    apply iterateWord_polyTime (step g) (step_polyTime g hg)
      (fun L => 2*((c+1)*L+(e*L+d)*L)+1)
      (((PolynomialBound.constant 2).mul
        (((PolynomialBound.constant (c+1)).mul PolynomialBound.identity).add
          ((((PolynomialBound.constant e).mul PolynomialBound.identity).add
            (PolynomialBound.constant d)).mul PolynomialBound.identity))).add
        (PolynomialBound.constant 1))
    intro L a b hlen i hi
    let F0 := (firstWord (firstWord a)).length
    have hF0 : F0≤a.length :=
      Nat.le_trans (firstWord_length_le _) (firstWord_length_le _)
    have hcap : ∀acc x, (cappedStep g F0 (pairWords acc x)).length≤
        acc.length+c*x.length+(e*F0+d) := by
      intro acc x
      unfold cappedStep
      rw [firstWord_pair]
      by_cases h : (firstWord acc).length≤F0
      · simp only [h,ite_true]
        have h1 := hgrow acc x
        have h2 : e*(firstWord acc).length≤e*F0 := Nat.mul_le_mul_left _ h
        omega
      · simp only [h,ite_false]
        omega
    have heq := (step_capped g F0 hctx i a (Nat.le_refl _)).1
    rw [heq]
    have hb := (iter_bound (cappedStep g F0) c (e*F0+d) hcap i a).1
    have h1 : (c+1)*a.length≤(c+1)*L := Nat.mul_le_mul_left _ (by omega)
    have h2 : e*F0≤e*L := Nat.mul_le_mul_left _ (by omega)
    have h3 : (e*F0+d)*i≤(e*L+d)*L := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hall := polyTime_comp (g:=firstWord) firstWord_polyTime
    (iterateWith_polyTime (step g) (fun w => w) (fun w => w) hiter polyTime_id polyTime_id)
  exact polyTime_congr (fun w => rfl) hall

/-! ### Small registered constructors -/

/-- `pairWords [] w`: one more cell than `w`; used as unary successor. -/
def succWord (f : Word → Word) (w : Word) : Word := pairWords [] (f w)

theorem succWord_length (f : Word → Word) (w : Word) : (succWord f w).length=(f w).length+1 := by
  simp [succWord,Complexity.pairWords_length]; omega

theorem succWord_polyTime (f : Word → Word) (hf : PolyTime f) : PolyTime (succWord f) :=
  pair_const_polyTime [] f hf

end ConvexUnfolding.SectionG.EdgeWordTools
