module

public import ConvexUnfolding.Nets.Registered.Gamma
public import ConvexUnfolding.Machines.RegisteredListFold

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Budgeted registered iteration (explicit size accounting for growing rational states)

Module `ConvexUnfolding.Nets.Registered.Budgeted`.

The design notes risk 3: an iteration whose state carries growing exact rationals (an SSA circuit
evaluator at `u = 4^-k`, a keyed history, …) has no all-input size bound in general, so
`iterateWord_polyTime` cannot be applied to the raw step. This module separates the two
concerns: the step is run under an explicit **budget word** `B`; a round whose result would be
longer than `|B|` is refused (the state is kept). Then

* `budgetedW_polyTime : PolyTime f → PolyTime (budgetedW f)` holds on **every** input with no
  size hypothesis (every state has length at most `4L+1`), and
* `budgetedW_spec`: if along the actual trajectory every result fits in the budget,
  `budgetedW f (pairWords (pairWords B s) cnt) = iter f |cnt| s`.

So the meaning theorem of a budgeted stage needs exactly a size bound on the *valid* trajectory
(e.g. from `Con.SizeBoundsStatement`), while its running time needs nothing. The budget word is
produced by a registered program such as `budgetW c d` (`ConvexUnfolding.Nets.Registered.Composition`) or any
polynomial-length word.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.SignedRationalField (lessOf lessOf_spec lessOf_polyTime)

theorem value_replicate_true (n : Nat) : value (List.replicate n true)+1=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show bit true+2*value (List.replicate n true)+1=2^(n+1)
    rw [Nat.pow_succ]; simp [bit]; omega

theorem replicate_true_lt (m n : Nat) :
    value (List.replicate m true)<value (List.replicate n true) ↔ m<n := by
  have hm := value_replicate_true m
  have hn := value_replicate_true n
  constructor
  · intro h
    have : 2^m<2^n := by omega
    exact (Nat.pow_lt_pow_iff_right (by decide)).mp this
  · intro h
    have : 2^m<2^n := Nat.pow_lt_pow_right (by decide) h
    omega

/-- `[decide (|f (second a)| ≤ |first a|)]`. -/
def fitsW (f : W → W) : W → W :=
  combine (fun b _ => !b)
    (lessOf (fun a => shiftW (fun _ => true) (firstWord a))
      (fun a => shiftW (fun _ => true) (f (secondWord a))))
    (fun a => a)

theorem fitsW_spec (f : W → W) (a : W) :
    fitsW f a=[decide ((f (secondWord a)).length≤(firstWord a).length)] := by
  simp only [fitsW,combine_spec,lessOf_spec,shiftW_spec,List.map_const',List.reverse_replicate,
    List.headD_cons]
  have e := replicate_true_lt (firstWord a).length (f (secondWord a)).length
  by_cases h : (firstWord a).length<(f (secondWord a)).length
  · have h' := e.mpr h
    simp [h'] <;> omega
  · have h' : ¬value (List.replicate (firstWord a).length true)<
        value (List.replicate (f (secondWord a)).length true) := fun h'' => h (e.mp h'')
    simp [h'] <;> omega

theorem fitsW_polyTime (f : W → W) (hf : PolyTime f) : PolyTime (fitsW f) :=
  combine_polyTime _ _ _
    (lessOf_polyTime _ _ (polyTime_comp (g:=shiftW _) (shiftW_polyTime _) firstWord_polyTime)
      (polyTime_comp (g:=shiftW _) (shiftW_polyTime _) (polyTime_comp (g:=f) hf secondWord_polyTime)))
    polyTime_id

/-- One budgeted round on `pairWords B s`. -/
def budStep (f : W → W) : W → W :=
  pairWith firstWord (condWord (fitsW f) (fun a => f (secondWord a)) secondWord)

theorem budStep_polyTime (f : W → W) (hf : PolyTime f) : PolyTime (budStep f) :=
  pairWith_polyTime _ _ firstWord_polyTime
    (condWord_polyTime _ _ _ (fitsW_polyTime f hf) (polyTime_comp (g:=f) hf secondWord_polyTime)
      secondWord_polyTime)

theorem budStep_spec (f : W → W) (a : W) :
    budStep f a=pairWords (firstWord a)
      (if (f (secondWord a)).length≤(firstWord a).length then f (secondWord a) else secondWord a) := by
  simp only [budStep,pairWith,condWord_spec,fitsW_spec,List.headD_cons]
  by_cases h : (f (secondWord a)).length≤(firstWord a).length <;> simp [h]

theorem iter_budStep_shape (f : W → W) : ∀(i : Nat) (a : W),
    firstWord (iter (budStep f) i a)=firstWord a ∧
      (secondWord (iter (budStep f) i a)).length≤max (firstWord a).length (secondWord a).length := by
  intro i
  induction i with
  | zero => intro a; simp; omega
  | succ i ih =>
    intro a
    obtain ⟨h1,h2⟩ := ih a
    rw [iter_succ_outer,budStep_spec,firstWord_pair,secondWord_pair,h1]
    refine ⟨rfl,?_⟩
    split
    · rw [h1] at *; omega
    · omega

theorem iter_budStep_length (f : W → W) (i : Nat) (a : W) :
    (iter (budStep f) i a).length≤4*a.length+1 := by
  cases i with
  | zero => simp; omega
  | succ i =>
    obtain ⟨h1,h2⟩ := iter_budStep_shape f i a
    have p := projections_length a
    rw [iter_succ_outer,budStep_spec,h1]
    have hs := (iter_budStep_shape f 1 (iter (budStep f) i a))
    simp only [Complexity.pairWords_length]
    split
    · omega
    · omega

/-- `budgetedW f (pairWords (pairWords B s) cnt)`: `|cnt|` budgeted rounds, then the state. -/
def budgetedW (f : W → W) (w : W) : W := secondWord (iterateWord (budStep f) w)

theorem budgetedW_polyTime (f : W → W) (hf : PolyTime f) : PolyTime (budgetedW f) :=
  polyTime_comp (g:=secondWord) secondWord_polyTime
    (iterateWord_polyTime _ (budStep_polyTime f hf) (fun L => 4*L+1)
      (((PolynomialBound.constant 4).mul PolynomialBound.identity).add (PolynomialBound.constant 1))
      (fun L a b hlen i _ => by have := iter_budStep_length f i a; omega))

theorem iter_budStep_fits (f : W → W) (B : W) : ∀(n : Nat) (s : W),
    (∀j, j<n → (f (iter f j s)).length≤B.length) →
      iter (budStep f) n (pairWords B s)=pairWords B (iter f n s) := by
  intro n
  induction n with
  | zero => intro s _; rfl
  | succ n ih =>
    intro s h
    have h0 := h 0 (by omega)
    rw [iter_succ,budStep_spec,firstWord_pair,secondWord_pair]
    simp only [iter_zero] at h0
    rw [ite_eq_left h0,ih (f s) (fun j hj => by have := h (j+1) (by omega); rwa [iter_succ] at this),
      iter_succ]

/-- **Meaning of budgeted iteration**: equal to plain iteration whenever the actual trajectory
fits in the budget. -/
theorem budgetedW_spec (f : W → W) (B s cnt : W)
    (h : ∀j, j<cnt.length → (f (iter f j s)).length≤B.length) :
    budgetedW f (pairWords (pairWords B s) cnt)=iter f cnt.length s := by
  simp [budgetedW,iter_budStep_fits f B cnt.length s h]

end ConvexUnfolding.SectionI.Reg
