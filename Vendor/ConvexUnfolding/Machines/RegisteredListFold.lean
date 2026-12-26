module

public import ConvexUnfolding.Machines.RegisteredIteration
public import ConvexUnfolding.Machines.RegisteredSelection
public import ConvexUnfolding.Machines.RegisteredWordViews

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Registered left folds over an encoded list of words. A list is the empty
word or `pairWords head tail`. One round tests the remaining list for
emptiness, and either leaves the state unchanged or replaces the accumulator
by the supplied registered transducer applied to `pairWords accumulator head`.
The loop is the bounded iteration with the input itself as its
counter, so every round, including idle rounds after the list is exhausted
and all rounds on malformed states, is executed and charged.

The polynomial-time theorem assumes an all-input linear growth bound on the
step transducer. It is a property of that function, used to bound every
intermediate state; it is not a correctness or runtime field.
-/

@[expose] public section
namespace ConvexUnfolding.SectionF.RegisteredListFold

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredSelection

/-- The empty word is the empty list; a pair is a head and an encoded tail. -/
def encodeList : List Word → Word
  | [] => []
  | x::xs => pairWords x (encodeList xs)

theorem pairWords_ne_nil (a b : Word) : pairWords a b≠[] := by simp [pairWords]

theorem pairWords_length (a b : Word) : (pairWords a b).length=2*a.length+1+b.length := by
  simp [pairWords]; omega

theorem encodeList_length (xs : List Word) : xs.length≤(encodeList xs).length := by
  induction xs with
  | nil => simp [encodeList]
  | cons x xs ih => simp only [encodeList,List.length_cons,pairWords_length]; omega

/-- One registered bit: whether the word has at least one cell. -/
def nonemptyWord (w : Word) : Word := RegisteredWordViews.headWord (duplicate w)

theorem nonemptyWord_spec (w : Word) : nonemptyWord w=[decide (w≠[])] := by
  cases w <;> simp [nonemptyWord,RegisteredWordViews.headWord_spec,duplicate,pairWords,
    List.replicate_succ]

theorem nonemptyWord_polyTime : PolyTime nonemptyWord :=
  polyTime_comp (g:=RegisteredWordViews.headWord) RegisteredWordViews.headWord_polyTime
    duplicate_polyTime

def advance (g : Word → Word) : Word → Word :=
  pairWith (fun a => g (pairWith firstWord (fun a => firstWord (secondWord a)) a))
    (fun a => secondWord (secondWord a))

def step (g : Word → Word) : Word → Word :=
  condWord (fun a => nonemptyWord (secondWord a)) (advance g) (fun a => a)

theorem step_polyTime (g : Word → Word) (hg : PolyTime g) : PolyTime (step g) :=
  condWord_polyTime _ _ _
    (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime secondWord_polyTime)
    (pairWith_polyTime _ _
      (polyTime_comp (g:=g) hg (pairWith_polyTime _ _ firstWord_polyTime
        (firstWord_polyTime.comp secondWord_polyTime)))
      (secondWord_polyTime.comp secondWord_polyTime))
    polyTime_id

theorem step_spec (g : Word → Word) (a : Word) :
    step g a=if secondWord a≠[] then
      pairWords (g (pairWords (firstWord a) (firstWord (secondWord a))))
        (secondWord (secondWord a)) else a := by
  simp only [step,condWord_spec,nonemptyWord_spec,advance,pairWith]
  by_cases h : secondWord a=[] <;> simp [h]

theorem step_nil (g : Word → Word) (acc : Word) : step g (pairWords acc [])=pairWords acc [] := by
  simp [step_spec]

theorem step_cons (g : Word → Word) (acc x rest : Word) :
    step g (pairWords acc (pairWords x rest))=pairWords (g (pairWords acc x)) rest := by
  simp [step_spec,pairWords_ne_nil]

/-- Enough rounds consume the whole encoded list and then idle. -/
theorem iter_fold (g : Word → Word) :
    ∀(k : Nat) (xs : List Word) (acc : Word), xs.length≤k →
      iter (step g) k (pairWords acc (encodeList xs))=
        pairWords (xs.foldl (fun a x => g (pairWords a x)) acc) [] := by
  intro k
  induction k with
  | zero =>
    intro xs acc h
    cases xs with
    | nil => rfl
    | cons x xs => simp at h
  | succ k ih =>
    intro xs acc h
    cases xs with
    | nil =>
      rw [iter_succ]
      simp only [encodeList,step_nil]
      exact ih [] acc (Nat.zero_le _)
    | cons x xs =>
      rw [iter_succ]
      simp only [encodeList,step_cons,List.foldl_cons]
      exact ih xs _ (by simpa using h)

/-- The fold transducer: iterate once per input cell, then project. -/
def foldWord (g : Word → Word) (w : Word) : Word := firstWord (iter (step g) w.length w)

theorem foldWord_spec (g : Word → Word) (acc : Word) (xs : List Word) :
    foldWord g (pairWords acc (encodeList xs))=xs.foldl (fun a x => g (pairWords a x)) acc := by
  unfold foldWord
  rw [iter_fold g _ xs acc (by
    have := encodeList_length xs
    rw [pairWords_length]
    omega)]
  simp

/-- Weighted size of a state: accumulator plus `(c+1)` times the remainder. -/
def measure (c : Nat) (a : Word) : Nat := (firstWord a).length+(c+1)*(secondWord a).length

theorem measure_le (c : Nat) (a : Word) : measure c a≤(c+1)*a.length := by
  have h := projections_length a
  have h1 := Nat.mul_le_mul_left (c+1) h
  rw [Nat.mul_add] at h1
  have h2 : (firstWord a).length≤(c+1)*(firstWord a).length := Nat.le_mul_of_pos_left _ (by omega)
  unfold measure
  omega

theorem step_measure (g : Word → Word) (c d : Nat)
    (hgrow : ∀acc x : Word, (g (pairWords acc x)).length≤acc.length+c*x.length+d) (a : Word) :
    (step g a).length≤max a.length (2*(measure c a+d)+1) ∧
      measure c (step g a)≤measure c a+d := by
  rw [step_spec]
  by_cases h : secondWord a=[]
  · simp only [h,ne_eq,not_true_eq_false,ite_false]
    exact ⟨Nat.le_max_left _ _,Nat.le_add_right _ _⟩
  · simp only [h,ne_eq,not_false_eq_true,ite_true]
    have hp := projections_length (secondWord a)
    have hg := hgrow (firstWord a) (firstWord (secondWord a))
    have hmul := Nat.mul_le_mul_left (c+1) hp
    rw [Nat.mul_add,Nat.add_mul,Nat.one_mul] at hmul
    have ht : (secondWord (secondWord a)).length≤(c+1)*(secondWord (secondWord a)).length :=
      Nat.le_mul_of_pos_left _ (by omega)
    simp only [measure,firstWord_pair,secondWord_pair,pairWords_length]
    generalize (g (pairWords (firstWord a) (firstWord (secondWord a)))).length=G at *
    generalize c*(firstWord (secondWord a)).length=CH at *
    generalize (c+1)*(secondWord (secondWord a)).length=CT at *
    generalize (c+1)*(secondWord a).length=CS at *
    constructor
    · apply Nat.le_trans _ (Nat.le_max_right _ _)
      omega
    · omega

theorem iter_bound (g : Word → Word) (c d : Nat)
    (hgrow : ∀acc x : Word, (g (pairWords acc x)).length≤acc.length+c*x.length+d) :
    ∀(k : Nat) (a : Word), (iter (step g) k a).length≤2*((c+1)*a.length+d*k)+1 ∧
      measure c (iter (step g) k a)≤measure c a+d*k := by
  intro k
  induction k with
  | zero =>
    intro a
    have h : a.length≤(c+1)*a.length := Nat.le_mul_of_pos_left _ (by omega)
    simp only [iter_zero,Nat.mul_zero,Nat.add_zero]
    exact ⟨by omega,Nat.le_refl _⟩
  | succ k ih =>
    intro a
    obtain ⟨hl,hm⟩ := ih a
    obtain ⟨sl,sm⟩ := step_measure g c d hgrow (iter (step g) k a)
    have hma := measure_le c a
    rw [iter_succ_outer]
    have hk : d*(k+1)=d*k+d := Nat.mul_succ d k
    constructor
    · apply Nat.le_trans sl
      apply Nat.max_le.mpr
      constructor <;> omega
    · omega

/-- Registered folds with a linearly growing accumulator are polynomial time
on every input word. -/
theorem foldWord_polyTime (g : Word → Word) (hg : PolyTime g) (c d : Nat)
    (hgrow : ∀acc x : Word, (g (pairWords acc x)).length≤acc.length+c*x.length+d) :
    PolyTime (foldWord g) := by
  have hiter : PolyTime (iterateWord (step g)) := by
    apply iterateWord_polyTime (step g) (step_polyTime g hg) (fun L => 2*((c+1)*L+d*L)+1)
      ((((PolynomialBound.constant 2).mul
        (((PolynomialBound.constant (c+1)).mul PolynomialBound.identity).add
          ((PolynomialBound.constant d).mul PolynomialBound.identity)))).add
        (PolynomialBound.constant 1))
    intro L a b hlen i hi
    have h := (iter_bound g c d hgrow i a).1
    have h1 : (c+1)*a.length≤(c+1)*L := Nat.mul_le_mul_left _ (by omega)
    have h2 : d*i≤d*L := Nat.mul_le_mul_left _ (by omega)
    omega
  have hall := polyTime_comp (g:=firstWord) firstWord_polyTime
    (iterateWith_polyTime (step g) (fun w => w) (fun w => w) hiter polyTime_id polyTime_id)
  exact polyTime_congr (fun w => rfl) hall

/-! ### Universal and existential registered scans -/

def allStep (test : Word → Word) : Word → Word :=
  RegisteredBooleanWords.combine (· && ·) firstWord (fun v => test (secondWord v))
def anyStep (test : Word → Word) : Word → Word :=
  RegisteredBooleanWords.combine (· || ·) firstWord (fun v => test (secondWord v))

def allWord (test : Word → Word) (w : Word) : Word :=
  foldWord (allStep test) (pairWith (constWord [true]) (fun w => w) w)
def anyWord (test : Word → Word) (w : Word) : Word :=
  foldWord (anyStep test) (pairWith (constWord [false]) (fun w => w) w)

theorem foldl_all (p : Word → Bool) (xs : List Word) (b : Bool) :
    xs.foldl (fun a x => [a.headD false && p x]) [b]=[b && xs.all p] := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,List.all_cons]
    change List.foldl (fun a x => [a.headD false && p x]) [b && p x] xs=_
    rw [ih,Bool.and_assoc]

theorem foldl_any (p : Word → Bool) (xs : List Word) (b : Bool) :
    xs.foldl (fun a x => [a.headD false || p x]) [b]=[b || xs.any p] := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,List.any_cons]
    change List.foldl (fun a x => [a.headD false || p x]) [b || p x] xs=_
    rw [ih,Bool.or_assoc]

theorem allWord_spec (test : Word → Word) (xs : List Word) :
    allWord test (encodeList xs)=[xs.all (fun x => (test x).headD false)] := by
  have h := foldl_all (fun x => (test x).headD false) xs true
  simp only [allWord,pairWith,constWord,foldWord_spec,allStep,
    RegisteredBooleanWords.combine_spec,firstWord_pair,secondWord_pair]
  simpa using h

theorem anyWord_spec (test : Word → Word) (xs : List Word) :
    anyWord test (encodeList xs)=[xs.any (fun x => (test x).headD false)] := by
  have h := foldl_any (fun x => (test x).headD false) xs false
  simp only [anyWord,pairWith,constWord,foldWord_spec,anyStep,
    RegisteredBooleanWords.combine_spec,firstWord_pair,secondWord_pair]
  simpa using h

theorem allWord_polyTime (test : Word → Word) (ht : PolyTime test) : PolyTime (allWord test) := by
  have hstep : PolyTime (allStep test) :=
    RegisteredBooleanWords.combine_polyTime _ _ _ firstWord_polyTime
      (polyTime_comp (g:=test) ht secondWord_polyTime)
  have hfold := foldWord_polyTime (allStep test) hstep 0 1 (by
    intro acc x
    simp [allStep,RegisteredBooleanWords.combine_spec])
  exact polyTime_comp (g:=foldWord (allStep test)) hfold
    (pairWith_polyTime _ _ (constWord_polyTime [true]) polyTime_id)

theorem anyWord_polyTime (test : Word → Word) (ht : PolyTime test) : PolyTime (anyWord test) := by
  have hstep : PolyTime (anyStep test) :=
    RegisteredBooleanWords.combine_polyTime _ _ _ firstWord_polyTime
      (polyTime_comp (g:=test) ht secondWord_polyTime)
  have hfold := foldWord_polyTime (anyStep test) hstep 0 1 (by
    intro acc x
    simp [anyStep,RegisteredBooleanWords.combine_spec])
  exact polyTime_comp (g:=foldWord (anyStep test)) hfold
    (pairWith_polyTime _ _ (constWord_polyTime [false]) polyTime_id)

/-! ### Scans that carry a fixed context word

The accumulator is `pairWords context [bit]`. Each round recomputes nothing
about the context: it is copied, and the supplied registered test is applied
to `pairWords context element`. -/

theorem firstWord_double_length (a : Word) : 2*(firstWord a).length≤a.length := by
  cases h : StackPair.decodePair a with
  | none => simp [(projections_malformed a h).1]
  | some p =>
    rcases p with ⟨x,y⟩
    have hw := (StackPair.decodePair_eq_some_iff a x y).mp h
    subst hw
    rw [firstWord_pair,pairWords_length]
    omega

def scanStep (op : Bool → Bool → Bool) (test : Word → Word) : Word → Word :=
  pairWith (fun v => firstWord (firstWord v))
    (RegisteredBooleanWords.combine op (fun v => secondWord (firstWord v))
      (fun v => test (pairWith (fun v => firstWord (firstWord v)) secondWord v)))

theorem scanStep_pair (op : Bool → Bool → Bool) (test : Word → Word) (ctx x : Word) (b : Bool) :
    scanStep op test (pairWords (pairWords ctx [b]) x)=
      pairWords ctx [op b ((test (pairWords ctx x)).headD false)] := by
  simp [scanStep,pairWith,RegisteredBooleanWords.combine_spec]

theorem scanStep_polyTime (op : Bool → Bool → Bool) (test : Word → Word) (ht : PolyTime test) :
    PolyTime (scanStep op test) :=
  pairWith_polyTime _ _ (firstWord_polyTime.comp firstWord_polyTime)
    (RegisteredBooleanWords.combine_polyTime _ _ _ (secondWord_polyTime.comp firstWord_polyTime)
      (polyTime_comp (g:=test) ht
        (pairWith_polyTime _ _ (firstWord_polyTime.comp firstWord_polyTime) secondWord_polyTime)))

theorem scanStep_growth (op : Bool → Bool → Bool) (test : Word → Word) (acc x : Word) :
    (scanStep op test (pairWords acc x)).length≤acc.length+0*x.length+2 := by
  have h := firstWord_double_length acc
  simp only [scanStep,pairWith,RegisteredBooleanWords.combine_spec,firstWord_pair,
    pairWords_length,List.length_cons,List.length_nil]
  omega

def scanWith (op : Bool → Bool → Bool) (start : Bool) (test : Word → Word) (w : Word) : Word :=
  secondWord (foldWord (scanStep op test)
    (pairWith (pairWith firstWord (constWord [start])) secondWord w))

theorem scan_foldl (op : Bool → Bool → Bool) (test : Word → Word) (ctx : Word)
    (xs : List Word) (b : Bool) :
    xs.foldl (fun a x => scanStep op test (pairWords a x)) (pairWords ctx [b])=
      pairWords ctx [xs.foldl (fun b x => op b ((test (pairWords ctx x)).headD false)) b] := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,scanStep_pair,ih,List.foldl_cons]

theorem scanWith_spec (op : Bool → Bool → Bool) (start : Bool) (test : Word → Word)
    (ctx : Word) (xs : List Word) :
    scanWith op start test (pairWords ctx (encodeList xs))=
      [xs.foldl (fun b x => op b ((test (pairWords ctx x)).headD false)) start] := by
  simp only [scanWith,pairWith,constWord,firstWord_pair,secondWord_pair,foldWord_spec,scan_foldl]

theorem scanWith_polyTime (op : Bool → Bool → Bool) (start : Bool) (test : Word → Word)
    (ht : PolyTime test) : PolyTime (scanWith op start test) := by
  have hfold := foldWord_polyTime (scanStep op test) (scanStep_polyTime op test ht) 0 2
    (scanStep_growth op test)
  exact polyTime_comp (g:=secondWord) secondWord_polyTime
    (polyTime_comp (g:=foldWord (scanStep op test)) hfold
      (pairWith_polyTime _ _
        (pairWith_polyTime _ _ firstWord_polyTime (constWord_polyTime [start])) secondWord_polyTime))

theorem foldl_and (p : Word → Bool) (xs : List Word) (b : Bool) :
    xs.foldl (fun b x => b && p x) b=(b && xs.all p) := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons,ih,List.all_cons,Bool.and_assoc]

theorem foldl_or (p : Word → Bool) (xs : List Word) (b : Bool) :
    xs.foldl (fun b x => b || p x) b=(b || xs.any p) := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons,ih,List.any_cons,Bool.or_assoc]

/-- Universal scan with context. -/
def allWith (test : Word → Word) : Word → Word := scanWith (· && ·) true test
/-- Existential scan with context. -/
def anyWith (test : Word → Word) : Word → Word := scanWith (· || ·) false test

theorem allWith_spec (test : Word → Word) (ctx : Word) (xs : List Word) :
    allWith test (pairWords ctx (encodeList xs))=
      [xs.all (fun x => (test (pairWords ctx x)).headD false)] := by
  rw [allWith,scanWith_spec,foldl_and,Bool.true_and]

theorem anyWith_spec (test : Word → Word) (ctx : Word) (xs : List Word) :
    anyWith test (pairWords ctx (encodeList xs))=
      [xs.any (fun x => (test (pairWords ctx x)).headD false)] := by
  rw [anyWith,scanWith_spec,foldl_or,Bool.false_or]

theorem allWith_polyTime (test : Word → Word) (ht : PolyTime test) : PolyTime (allWith test) :=
  scanWith_polyTime _ _ test ht
theorem anyWith_polyTime (test : Word → Word) (ht : PolyTime test) : PolyTime (anyWith test) :=
  scanWith_polyTime _ _ test ht

/-! ### Dropping and indexing by a unary counter word -/

/-- Drop one list element for each cell of the counter word. -/
def dropWord : Word → Word := iterateWord secondWord

theorem dropWord_polyTime : PolyTime dropWord :=
  iterateWord_polyTime_of_nonexpanding secondWord secondWord_polyTime (by
    intro a
    have := projections_length a
    omega)

theorem iter_second_encodeList :
    ∀(k : Nat) (xs : List Word), iter secondWord k (encodeList xs)=encodeList (xs.drop k) := by
  intro k
  induction k with
  | zero => intro xs; rfl
  | succ k ih =>
    intro xs
    cases xs with
    | nil =>
      rw [iter_succ]
      have h : secondWord (encodeList [])=encodeList [] := (projections_malformed [] rfl).2
      rw [h,ih []]
      simp
    | cons x xs =>
      rw [iter_succ]
      simp only [encodeList,secondWord_pair,List.drop_succ_cons]
      exact ih xs

theorem dropWord_spec (xs : List Word) (counter : Word) :
    dropWord (pairWords (encodeList xs) counter)=encodeList (xs.drop counter.length) := by
  rw [dropWord,iterateWord_pair,iter_second_encodeList]

theorem firstWord_encodeList (ys : List Word) : firstWord (encodeList ys)=ys.headD [] := by
  cases ys with
  | nil => exact (projections_malformed [] rfl).1
  | cons y ys => simp [encodeList]

/-- The element at the unary index given by the counter length, or the empty
word past the end. -/
def nthWord (w : Word) : Word := firstWord (dropWord w)

theorem nthWord_polyTime : PolyTime nthWord :=
  polyTime_comp (g:=firstWord) firstWord_polyTime dropWord_polyTime

theorem nthWord_spec (xs : List Word) (counter : Word) :
    nthWord (pairWords (encodeList xs) counter)=xs.getD counter.length [] := by
  rw [nthWord,dropWord_spec,firstWord_encodeList]
  simp [List.headD_eq_head?_getD,List.head?_drop,List.getD_eq_getElem?_getD]

end ConvexUnfolding.SectionF.RegisteredListFold
