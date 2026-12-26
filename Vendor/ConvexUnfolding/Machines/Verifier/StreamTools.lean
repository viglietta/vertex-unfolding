module

public import ConvexUnfolding.Machines.Verifier.HullScanTools
public import ConvexUnfolding.Input.BinaryTargetParser

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Registered tools for converting the CUN bit stream (verifier stage 2)

* `iterateWord_polyTime_of_potential`: bounded iteration is registered
  polynomial time when each step grows the state by at most `c * B a + d` for a
  potential `B a ≤ a.length` that never increases. This covers loops that
  accumulate records parsed from a shrinking input suffix.
* `prefixW m`: the bit `[w.take m.length = m]` for a fixed word `m`.
* `dropBits k`: `w.drop k` for a fixed `k`.
* `capIter`/`capWord`: `unary (min (value v) s.length)` from a binary count `v`
  and a word `s`, by iteration over `s` (never over the count).
* `recordLoop rec`: run a registered record transducer `rec` (format
  `pairWords [tag] (pairWords item suffix)`) a unary number of times on the
  threaded suffix, accumulating items; `recordLoop_some` and
  `recordLoop_none` relate it exactly to the original `BinaryTarget.readMany`.
* `revWord`: list reversal on `encodeList`.

All `PolyTime` theorems hold on every input word.
-/

@[expose] public section
namespace ConvexUnfolding.SectionG.StreamTools

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionF.SignedRationalField
open ConvexUnfolding.SectionG.HullIndexing
open ConvexUnfolding.SectionG.HullScanTools

/-! ### Iteration under a non-increasing potential -/

theorem iter_potential (f : Complexity.Word → Complexity.Word) (B : Complexity.Word → Nat) (c d : Nat)
    (hBstep : ∀a, B (f a)≤B a) (hstep : ∀a, (f a).length≤a.length+c*B a+d) :
    ∀(i : Nat) (a : Complexity.Word), B (iter f i a)≤B a ∧
      (iter f i a).length≤a.length+i*(c*B a+d) := by
  intro i
  induction i with
  | zero => intro a; simp
  | succ i ih =>
    intro a
    obtain ⟨hb,hl⟩ := ih a
    rw [iter_succ_outer]
    have h1 := hBstep (iter f i a)
    have h2 := hstep (iter f i a)
    have h3 : c*B (iter f i a)≤c*B a := Nat.mul_le_mul_left _ hb
    refine ⟨Nat.le_trans h1 hb,?_⟩
    rw [Nat.succ_mul]
    omega

theorem iterateWord_polyTime_of_potential (f : Complexity.Word → Complexity.Word) (hf : PolyTime f)
    (B : Complexity.Word → Nat) (c d : Nat) (hB : ∀a, B a≤a.length) (hBstep : ∀a, B (f a)≤B a)
    (hstep : ∀a, (f a).length≤a.length+c*B a+d) : PolyTime (iterateWord f) := by
  apply iterateWord_polyTime f hf (fun L => L+L*(c*L+d))
    (PolynomialBound.identity.add (PolynomialBound.identity.mul
      (((PolynomialBound.constant c).mul PolynomialBound.identity).add (PolynomialBound.constant d))))
  intro L a b hlen i hi
  obtain ⟨_,hl⟩ := iter_potential f B c d hBstep hstep i a
  have hBa := hB a
  have h1 : c*B a≤c*L := Nat.mul_le_mul_left _ (by omega)
  have h2 : i*(c*B a+d)≤L*(c*L+d) := Nat.mul_le_mul (by omega) (by omega)
  omega

/-! ### A fixed prefix and a fixed number of dropped cells -/

/-- One bit: the word is nonempty and starts with `b`. -/
def headIs (b : Bool) : Complexity.Word → Complexity.Word :=
  combine (fun h ne => ne && (h == b)) RegisteredWordViews.headWord nonemptyWord

theorem headIs_spec (b : Bool) (w : Complexity.Word) :
    headIs b w=[decide (w.head?=some b)] := by
  cases w with
  | nil => simp [headIs,combine_spec,RegisteredWordViews.headWord_spec,nonemptyWord_spec]
  | cons x w =>
    simp [headIs,combine_spec,RegisteredWordViews.headWord_spec,nonemptyWord_spec]
    cases x <;> cases b <;> rfl

theorem headIs_polyTime (b : Bool) : PolyTime (headIs b) :=
  combine_polyTime _ _ _ RegisteredWordViews.headWord_polyTime nonemptyWord_polyTime

/-- The bit `[w.take m.length = m]`. -/
def prefixW : Complexity.Word → Complexity.Word → Complexity.Word
  | [] => constWord [true]
  | b::m => combine (· && ·) (headIs b) (fun w => prefixW m (RegisteredWordViews.tailWord w))

theorem prefixW_spec : ∀(m w : Complexity.Word), prefixW m w=[decide (w.take m.length=m)] := by
  intro m
  induction m with
  | nil => intro w; simp [prefixW,constWord]
  | cons b m ih =>
    intro w
    rw [prefixW,combine_spec,headIs_spec,ih]
    cases w with
    | nil => simp
    | cons x w =>
      simp only [RegisteredWordViews.tailWord,List.tail_cons,List.head?_cons,Option.some.injEq,
        List.length_cons,List.take_succ_cons,List.cons.injEq,List.headD_cons]
      by_cases h1 : x=b <;> by_cases h2 : List.take m.length w=m <;> simp [h1,h2]

theorem prefixW_polyTime : ∀(m : Complexity.Word), PolyTime (prefixW m) := by
  intro m
  induction m with
  | nil => exact constWord_polyTime _
  | cons b m ih =>
    exact combine_polyTime _ _ _ (headIs_polyTime b)
      (polyTime_comp (g:=prefixW m) ih RegisteredWordViews.tailWord_polyTime)

/-- Drop a fixed number of cells. -/
def dropBits (k : Nat) (w : Complexity.Word) : Complexity.Word :=
  iterateWord RegisteredWordViews.tailWord (pairWith (fun w => w) (constWord (unary k)) w)

theorem iter_tail (k : Nat) (w : Complexity.Word) :
    iter RegisteredWordViews.tailWord k w=w.drop k := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [iter_succ,ih]
    cases w <;> simp [RegisteredWordViews.tailWord]

theorem dropBits_spec (k : Nat) (w : Complexity.Word) : dropBits k w=w.drop k := by
  simp [dropBits,pairWith,constWord,iter_tail]

theorem dropBits_polyTime (k : Nat) : PolyTime (dropBits k) :=
  polyTime_comp (g:=iterateWord RegisteredWordViews.tailWord)
    (iterateWord_polyTime_of_nonexpanding _ RegisteredWordViews.tailWord_polyTime
      (fun a => by simp [RegisteredWordViews.tailWord]))
    (pairWith_polyTime _ _ polyTime_id (constWord_polyTime _))

/-! ### Capped unary form of a binary count, iterated over a word -/

/-- State `pairWords v u`: extend the unary `u` while its value is below `value v`. -/
def capIter : Complexity.Word → Complexity.Word :=
  pairWith firstWord
    (condWord (lessOf (fun a => binOf (secondWord a)) firstWord)
      (fun a => appendWord (pairWith secondWord (constWord [true]) a)) secondWord)

theorem capIter_pair (v u : Complexity.Word) :
    capIter (pairWords v u)=pairWords v (if u.length<value v then u++[true] else u) := by
  simp [capIter,pairWith,condWord_spec,lessOf_spec,binOf_value,constWord]

theorem capIter_polyTime : PolyTime capIter :=
  pairWith_polyTime _ _ firstWord_polyTime
    (condWord_polyTime _ _ _
      (lessOf_polyTime _ _ (polyTime_comp (g:=binOf) binOf_polyTime secondWord_polyTime)
        firstWord_polyTime)
      (polyTime_comp (g:=appendWord) appendWord_polyTime
        (pairWith_polyTime _ _ secondWord_polyTime (constWord_polyTime _)))
      secondWord_polyTime)

theorem capIter_length (a : Complexity.Word) : (capIter a).length≤a.length+2 := by
  have hr := repair_length a
  rw [Complexity.pairWords_length] at hr
  rw [capIter,pairWith,condWord_spec]
  split
  · simp only [pairWith,constWord,appendWord_pair,Complexity.pairWords_length,List.length_append,
      List.length_cons,List.length_nil]
    omega
  · simp only [Complexity.pairWords_length]
    omega

theorem iter_capIter (v : Complexity.Word) :
    ∀(k j : Nat), j≤value v →
      iter capIter k (pairWords v (unary j))=pairWords v (unary (min (value v) (j+k))) := by
  intro k
  induction k with
  | zero => intro j hj; simp [Nat.min_eq_right hj]
  | succ k ih =>
    intro j hj
    rw [iter_succ,capIter_pair,unary_length]
    by_cases h : j<value v
    · simp only [h,↓reduceIte]
      rw [unary_succ,ih (j+1) (by omega)]
      congr 3
      omega
    · simp only [h,↓reduceIte]
      rw [ih j hj]
      congr 2
      omega

/-- Input `pairWords v s`; output `unary (min (value v) s.length)`. -/
def capWord (w : Complexity.Word) : Complexity.Word :=
  secondWord (iterateWord capIter (pairWith (pairWith firstWord (constWord [])) secondWord w))

theorem capWord_spec (v s : Complexity.Word) :
    capWord (pairWords v s)=unary (min (value v) s.length) := by
  have h := iter_capIter v s.length 0 (Nat.zero_le _)
  simp only [Nat.zero_add] at h
  simp only [capWord,pairWith,firstWord_pair,secondWord_pair,constWord,iterateWord_pair]
  change secondWord (iter capIter s.length (pairWords v (unary 0)))=_
  rw [h,secondWord_pair]

theorem capWord_polyTime : PolyTime capWord :=
  polyTime_comp (g:=secondWord) secondWord_polyTime
    (polyTime_comp (g:=iterateWord capIter)
      (iterateWord_polyTime_of_additive capIter capIter_polyTime 2 capIter_length)
      (pairWith_polyTime _ _ (pairWith_polyTime _ _ firstWord_polyTime (constWord_polyTime _))
        secondWord_polyTime))

/-! ### Reversal of an encoded list -/

def revStep : Complexity.Word → Complexity.Word := pairWith secondWord firstWord

def revWord (w : Complexity.Word) : Complexity.Word :=
  foldWord revStep (pairWith (constWord []) (fun w => w) w)

theorem foldl_revStep (xs acc : List Complexity.Word) :
    xs.foldl (fun a x => revStep (pairWords a x)) (encodeList acc)=encodeList (xs.reverse++acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons]
    have : revStep (pairWords (encodeList acc) x)=encodeList (x::acc) := by
      simp [revStep,pairWith,encodeList]
    rw [this,ih]
    simp

theorem revWord_spec (xs : List Complexity.Word) : revWord (encodeList xs)=encodeList xs.reverse := by
  have h := foldl_revStep xs []
  simp only [List.append_nil] at h
  simp only [revWord,pairWith,constWord,foldWord_spec]
  exact h

theorem revWord_polyTime : PolyTime revWord := by
  have hfold := foldWord_polyTime revStep (pairWith_polyTime _ _ secondWord_polyTime firstWord_polyTime)
    2 1 (by intro acc x; simp [revStep,pairWith]; omega)
  exact polyTime_comp (g:=foldWord revStep) hfold
    (pairWith_polyTime _ _ (constWord_polyTime []) polyTime_id)

/-! ### Record loops -/

/-- Record fields `pairWords [tag] (pairWords item suffix)`. -/
def tagOfR (r : Complexity.Word) := firstWord r
def itemOfR (r : Complexity.Word) := firstWord (secondWord r)
def suffixOfR (r : Complexity.Word) := secondWord (secondWord r)

/-- State `pairWords [ok] (pairWords suffix accumulator)`. -/
def loopStep (rec : Complexity.Word → Complexity.Word) : Complexity.Word → Complexity.Word :=
  pairWith (combine (· && ·) firstWord (fun a => tagOfR (rec (firstWord (secondWord a)))))
    (pairWith (fun a => suffixOfR (rec (firstWord (secondWord a))))
      (pairWith (fun a => itemOfR (rec (firstWord (secondWord a)))) (fun a => secondWord (secondWord a))))

theorem loopStep_pair (rec : Complexity.Word → Complexity.Word) (ok s acc : Complexity.Word) :
    loopStep rec (pairWords ok (pairWords s acc))=
      pairWords [ok.headD false && (tagOfR (rec s)).headD false]
        (pairWords (suffixOfR (rec s)) (pairWords (itemOfR (rec s)) acc)) := by
  simp [loopStep,pairWith,combine_spec]

theorem loopStep_polyTime (rec : Complexity.Word → Complexity.Word) (hr : PolyTime rec) :
    PolyTime (loopStep rec) := by
  have hs : PolyTime (fun a => rec (firstWord (secondWord a))) :=
    polyTime_comp (g:=rec) hr (firstWord_polyTime.comp secondWord_polyTime)
  exact pairWith_polyTime _ _
    (combine_polyTime _ _ _ firstWord_polyTime (polyTime_comp (g:=tagOfR) firstWord_polyTime hs))
    (pairWith_polyTime _ _
      (polyTime_comp (g:=suffixOfR) (secondWord_polyTime.comp secondWord_polyTime) hs)
      (pairWith_polyTime _ _ (polyTime_comp (g:=itemOfR) (firstWord_polyTime.comp secondWord_polyTime) hs)
        (secondWord_polyTime.comp secondWord_polyTime)))

theorem loopStep_bounds (rec : Complexity.Word → Complexity.Word) (c d : Nat)
    (hlen : ∀s, (rec s).length≤c*s.length+d)
    (hsuf : ∀s, (suffixOfR (rec s)).length≤s.length) (a : Complexity.Word) :
    (firstWord (secondWord (loopStep rec a))).length≤(firstWord (secondWord a)).length ∧
      (loopStep rec a).length≤a.length+(2*c)*(firstWord (secondWord a)).length+(2*d+5) := by
  have hr1 := repair_length a
  have hr2 := repair_length (secondWord a)
  generalize hs : firstWord (secondWord a)=s at hr2
  have hi : (itemOfR (rec s)).length≤(rec s).length := by
    have := projections_length (secondWord (rec s))
    have := secondWord_length_le (rec s)
    simp only [itemOfR]; omega
  have hl := hlen s
  have hsf := hsuf s
  simp only [loopStep,pairWith,combine_spec,firstWord_pair,secondWord_pair,hs]
  refine ⟨hsf,?_⟩
  simp only [Complexity.pairWords_length,List.length_cons,List.length_nil] at hr1 hr2 ⊢
  have hm : 2*(itemOfR (rec s)).length≤2*c*s.length+2*d := by
    have := Nat.mul_le_mul_left 2 (Nat.le_trans hi hl)
    rw [Nat.mul_add,←Nat.mul_assoc] at this
    exact this
  omega

/-- Input `pairWords suffix count`; run `rec` `count.length` times from an
empty accumulator; output the final state. -/
def recordLoop (rec : Complexity.Word → Complexity.Word) (w : Complexity.Word) : Complexity.Word :=
  iterateWord (loopStep rec)
    (pairWith (pairWith (constWord [true]) (pairWith firstWord (constWord []))) secondWord w)

theorem recordLoop_eq (rec : Complexity.Word → Complexity.Word) (s u : Complexity.Word) :
    recordLoop rec (pairWords s u)=iter (loopStep rec) u.length (pairWords [true] (pairWords s [])) := by
  simp [recordLoop,pairWith,constWord]

theorem recordLoop_polyTime (rec : Complexity.Word → Complexity.Word) (hr : PolyTime rec) (c d : Nat)
    (hlen : ∀s, (rec s).length≤c*s.length+d)
    (hsuf : ∀s, (suffixOfR (rec s)).length≤s.length) : PolyTime (recordLoop rec) := by
  have hiter := iterateWord_polyTime_of_potential (loopStep rec) (loopStep_polyTime rec hr)
    (fun a => (firstWord (secondWord a)).length) (2*c) (2*d+5)
    (fun a => Nat.le_trans (firstWord_length_le _) (secondWord_length_le a))
    (fun a => (loopStep_bounds rec c d hlen hsuf a).1)
    (fun a => (loopStep_bounds rec c d hlen hsuf a).2)
  exact polyTime_comp (g:=iterateWord (loopStep rec)) hiter
    (pairWith_polyTime _ _
      (pairWith_polyTime _ _ (constWord_polyTime _)
        (pairWith_polyTime _ _ firstWord_polyTime (constWord_polyTime _)))
      secondWord_polyTime)

/-- A false flag stays false. -/
theorem iter_loopStep_false (rec : Complexity.Word → Complexity.Word) :
    ∀(k : Nat) (s acc : Complexity.Word), ∃s' acc',
      iter (loopStep rec) k (pairWords [false] (pairWords s acc))=pairWords [false] (pairWords s' acc') := by
  intro k
  induction k with
  | zero => intro s acc; exact ⟨s,acc,rfl⟩
  | succ k ih =>
    intro s acc
    rw [iter_succ,loopStep_pair]
    simpa using ih _ _

/-- Exact agreement with the original `readMany` on success: the items are
represented, in reverse order in front of the previous accumulator. -/
theorem recordLoop_some {α : Type} (rec : Complexity.Word → Complexity.Word)
    (p : Complexity.Word → Option (α × Complexity.Word)) (Rep : Complexity.Word → α → Prop)
    (hok : ∀s x t, p s=some (x,t) → tagOfR (rec s)=[true] ∧ suffixOfR (rec s)=t ∧ Rep (itemOfR (rec s)) x) :
    ∀(n : Nat) (s : Complexity.Word) (xs : List α) (t : Complexity.Word) (acc : List Complexity.Word),
      BinaryTarget.readMany p n s=some (xs,t) →
      ∃ws, RepList Rep ws xs ∧
        iter (loopStep rec) n (pairWords [true] (pairWords s (encodeList acc)))=
          pairWords [true] (pairWords t (encodeList (ws.reverse++acc))) := by
  intro n
  induction n with
  | zero =>
    intro s xs t acc h
    simp only [BinaryTarget.readMany,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    exact ⟨[],RepList.nil,rfl⟩
  | succ n ih =>
    intro s xs t acc h
    cases hp : p s with
    | none => simp [BinaryTarget.readMany,hp] at h
    | some first =>
      rcases first with ⟨x,rest⟩
      cases hm : BinaryTarget.readMany p n rest with
      | none => simp [BinaryTarget.readMany,hp,hm] at h
      | some result =>
        rcases result with ⟨xs',t'⟩
        simp [BinaryTarget.readMany,hp,hm] at h
        rcases h with ⟨rfl,rfl⟩
        obtain ⟨htag,hsuf,hrep⟩ := hok s x rest hp
        obtain ⟨ws,hws,hiter⟩ := ih rest xs' t' (itemOfR (rec s)::acc) hm
        refine ⟨itemOfR (rec s)::ws,RepList.cons hrep hws,?_⟩
        rw [iter_succ,loopStep_pair,htag,hsuf]
        simp only [List.headD_cons,Bool.and_self]
        have he : pairWords (itemOfR (rec s)) (encodeList acc)=encodeList (itemOfR (rec s)::acc) := rfl
        rw [he,hiter]
        simp

/-- Exact agreement with the original `readMany` on failure: the flag is false. -/
theorem recordLoop_none {α : Type} (rec : Complexity.Word → Complexity.Word)
    (p : Complexity.Word → Option (α × Complexity.Word))
    (hok : ∀s x t, p s=some (x,t) → tagOfR (rec s)=[true] ∧ suffixOfR (rec s)=t)
    (hfail : ∀s, p s=none → (tagOfR (rec s)).headD false=false) :
    ∀(n : Nat) (s acc : Complexity.Word), BinaryTarget.readMany p n s=none →
      (firstWord (iter (loopStep rec) n (pairWords [true] (pairWords s acc)))).headD false=false := by
  intro n
  induction n with
  | zero => intro s acc h; simp [BinaryTarget.readMany] at h
  | succ n ih =>
    intro s acc h
    rw [iter_succ,loopStep_pair]
    cases hp : p s with
    | none =>
      rw [hfail s hp]
      obtain ⟨s',acc',he⟩ := iter_loopStep_false rec n (suffixOfR (rec s))
        (pairWords (itemOfR (rec s)) acc)
      simp only [List.headD_cons,Bool.and_false]
      rw [he]
      simp
    | some first =>
      rcases first with ⟨x,rest⟩
      obtain ⟨htag,hsuf⟩ := hok s x rest hp
      rw [htag,hsuf]
      simp only [List.headD_cons,Bool.and_self]
      apply ih
      cases hm : BinaryTarget.readMany p n rest with
      | none => rfl
      | some result => rcases result; simp [BinaryTarget.readMany,hp,hm] at h

end ConvexUnfolding.SectionG.StreamTools
