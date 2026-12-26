module

public import ConvexUnfolding.Nets.Registered.SourceInterface

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Generic registered tools for REG3

Module `ConvexUnfolding.Nets.Registered.Tools`.

Proved (every `PolyTime` statement holds on all input words, without hypotheses):
* `encodeList_append`: `encodeList (xs ++ ys) = encodeList xs ++ encodeList ys`;
* `lr_append`, `lr_map`, `lr_map2`: elementwise relations (`Reg.ListRel`) of appended / mapped lists;
* `listOf fs`: the encoded list of the outputs of a fixed (meta-level) list of programs,
  `listOf_spec`, `listOf_polyTime`;
* `iterateWord_polyTime_of_counter`: a registered iteration whose state is a pair
  `(counter, accumulator)`, where the counter grows by at most `d` cells per round and the
  accumulator by at most `c·|counter| + d`, is `PolyTime` (quadratic state bound). This is the
  pattern of a loop that appends binary-numbered records.

Nothing about the source compiler is proved here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg3

open Complexity
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open ConvexUnfolding.SectionI.Reg (ListRel)

/-! ## Lists -/

theorem encodeList_append (xs ys : List Word) :
    encodeList (xs++ys)=encodeList xs++encodeList ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show pairWords x (encodeList (xs++ys))=pairWords x (encodeList xs)++encodeList ys
    rw [ih]
    simp [pairWords]

theorem lr_append {α β : Type} {R : α → β → Prop} {as cs : List α} {bs ds : List β}
    (h1 : ListRel R as bs) (h2 : ListRel R cs ds) : ListRel R (as++cs) (bs++ds) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact ListRel.cons hab ih

theorem lr_map {α β γ : Type} {R : α → β → Prop} (F : γ → α) (G : γ → β) (h : ∀x, R (F x) (G x)) :
    ∀(l : List γ), ListRel R (l.map F) (l.map G) := by
  intro l
  induction l with
  | nil => exact ListRel.nil
  | cons x l ih => exact ListRel.cons (h x) ih

theorem lr_map2 {α β γ : Type} {R : α → β → Prop} (F : γ → α) (G : γ → β) (l : List γ)
    (h : ∀x, x∈l → R (F x) (G x)) : ListRel R (l.map F) (l.map G) := by
  induction l with
  | nil => exact ListRel.nil
  | cons x l ih =>
    exact ListRel.cons (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem pairWords_append (a b c : Word) : pairWords a b++c=pairWords a (b++c) := by
  simp [pairWords]

/-- Registered concatenation of two computed words. -/
def catF (f g : Word → Word) (w : Word) : Word := appendWord (pairWith f g w)

theorem catF_spec (f g : Word → Word) (w : Word) : catF f g w=f w++g w := by
  simp [catF,pairWith]

theorem catF_polyTime (f g : Word → Word) (hf : PolyTime f) (hg : PolyTime g) : PolyTime (catF f g) :=
  polyTime_comp (g:=appendWord) appendWord_polyTime (pairWith_polyTime f g hf hg)

/-! ## A fixed list of programs -/

/-- The encoded list of the outputs of the programs `fs` on the same input. -/
def listOf : List (Word → Word) → Word → Word
  | [] => constWord []
  | f::fs => pairWith f (listOf fs)

theorem listOf_spec (fs : List (Word → Word)) (w : Word) : listOf fs w=encodeList (fs.map (· w)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [listOf,pairWith,ih,List.map_cons]; rfl

theorem listOf_polyTime (fs : List (Word → Word)) (h : ∀f, f∈fs → PolyTime f) : PolyTime (listOf fs) := by
  induction fs with
  | nil => exact constWord_polyTime []
  | cons f fs ih =>
    exact pairWith_polyTime _ _ (h f (by simp)) (ih (fun g hg => h g (by simp [hg])))

/-! ## Iteration with a slowly growing counter -/

theorem pairWords_len (a b : Word) : (pairWords a b).length=2*a.length+1+b.length := by
  simp [pairWords]; omega

theorem pairShape' (w : Word) : 2*(firstWord w).length+(secondWord w).length≤w.length :=
  Reg.pairShape w

theorem iter_counter_first (f : Word → Word) (d : Nat)
    (h1 : ∀a, (firstWord (f a)).length≤(firstWord a).length+d) :
    ∀(i : Nat) (a : Word), (firstWord (iter f i a)).length≤(firstWord a).length+d*i := by
  intro i
  induction i with
  | zero => intro a; simp
  | succ i ih =>
    intro a
    rw [iter_succ]
    have e1 := ih (f a)
    have e2 := h1 a
    rw [Nat.mul_succ]
    omega

theorem iter_counter_second (f : Word → Word) (c d P : Nat)
    (h1 : ∀a, (firstWord (f a)).length≤(firstWord a).length+d)
    (h2 : ∀a, (secondWord (f a)).length≤(secondWord a).length+c*(firstWord a).length+d) :
    ∀(i : Nat) (a : Word), (firstWord a).length+d*i≤P →
      (secondWord (iter f i a)).length≤(secondWord a).length+i*(c*P+d) := by
  intro i
  induction i with
  | zero => intro a _; simp
  | succ i ih =>
    intro a ha
    rw [iter_succ]
    have e1 := h1 a
    have e2 := h2 a
    have hP : (firstWord (f a)).length+d*i≤P := by rw [Nat.mul_succ] at ha; omega
    have e3 := ih (f a) hP
    have hF : (firstWord a).length≤P := by omega
    have e4 : c*(firstWord a).length≤c*P := Nat.mul_le_mul_left c hF
    rw [Nat.succ_mul]
    omega

/-- A loop whose state is `pairWords counter acc`, the counter growing by at most `d` cells
and the accumulator by at most `c·|counter| + d` cells per round, is registered polynomial
time on every input. -/
theorem iterateWord_polyTime_of_counter (f : Word → Word) (hf : PolyTime f) (c d : Nat)
    (hshape : ∀a, f a=pairWords (firstWord (f a)) (secondWord (f a)))
    (h1 : ∀a, (firstWord (f a)).length≤(firstWord a).length+d)
    (h2 : ∀a, (secondWord (f a)).length≤(secondWord a).length+c*(firstWord a).length+d) :
    PolyTime (iterateWord f) := by
  apply iterateWord_polyTime f hf (fun L => L+2*(L+d*L)+1+L+L*(c*(L+d*L)+d))
    (((((PolynomialBound.identity.add ((PolynomialBound.constant 2).mul
      (PolynomialBound.identity.add ((PolynomialBound.constant d).mul PolynomialBound.identity)))).add
        (PolynomialBound.constant 1)).add PolynomialBound.identity).add
      (PolynomialBound.identity.mul (((PolynomialBound.constant c).mul
        (PolynomialBound.identity.add ((PolynomialBound.constant d).mul PolynomialBound.identity))).add
          (PolynomialBound.constant d)))))
  intro L a b hlen i hi
  cases i with
  | zero => simp; omega
  | succ j =>
    have hsa := pairShape' a
    have hdj : d*j≤d*L := Nat.mul_le_mul_left d (by omega)
    have hd1 : d*(j+1)≤d*L := Nat.mul_le_mul_left d (by omega)
    have hF := iter_counter_first f d h1 (j+1) a
    have hG := iter_counter_second f c d (L+d*L) h1 h2 (j+1) a (by omega)
    rw [iter_succ_outer] at hF hG
    rw [iter_succ_outer,hshape,pairWords_len]
    have hjL : (j+1)*(c*(L+d*L)+d)≤L*(c*(L+d*L)+d) := Nat.mul_le_mul_right _ (by omega)
    omega

end ConvexUnfolding.SectionI.Reg3
