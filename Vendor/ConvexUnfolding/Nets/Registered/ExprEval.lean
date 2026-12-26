module

public import ConvexUnfolding.Nets.Registered.Composition
public import ConvexUnfolding.Polyhedron.PointwiseEvaluation

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Registered exact evaluation of literal rational circuits

Module `ConvexUnfolding.Nets.Registered.ExprEval`.

For every literal circuit `e : SectionC.DividedDifference.Expr` the registered program
`evalW e` maps a word representing `u` to a
word representing `SectionC.PointwiseEvaluation.value u e`, the **total** value used by
`Con.physicalPoint` and `Con.facetRecord` (with `1/0 = 0`; the registered inverse is guarded
so that this holds without any `DefinedAt` hypothesis).

Proved:
* `natBits n` (little-endian binary of `n`), `value (natBits n) = n`;
* `ratWord q` represents `q` (`ratWord_represents`);
* `ratInvTotalW`, `Represents x q → Represents (ratInvTotalW x) (1/q)` for every `q`;
* `evalW_polyTime e : PolyTime (evalW e)` for **every** circuit `e` (structural induction; the
  exponent depends on `e`, which is fixed for a fixed circuit);
* `evalW_represents : Represents w u → Represents (evalW e w) (SectionC.PointwiseEvaluation.value u e)`;
* `halfPowW`: from a unary word of length `k`, a word representing `1/power k` (`= 2^-k`,
  `Con.squeezeOf k`), all-input `PolyTime`.

Scope note: `evalW e` is a registered program for a *fixed* circuit `e`. The circuits in
`(Con.reference H x).facets` depend on `x` (the source fan), so the core program needs either a
fixed template with input-dependent constants (use `RegisteredMap.mapWith` of
`ConvexUnfolding.Nets.Registered.RegisteredMap` with `evalW` on each element) or an input-driven SSA evaluator with an
explicit size budget (`ConvexUnfolding.Nets.Registered.Budgeted`). Neither the templates nor the size analysis of the source circuits are done here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.SignedRationalNormalization (encode signedValue)
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.SignedRationalField
open ConvexUnfolding.SectionF.SupportingPlaneProgram (Represents represents_zero)
open ConvexUnfolding.SectionC.DividedDifference (Expr)

/-! ## Binary words of natural numbers and rational constants -/

/-- Little-endian binary digits of `n` (no trailing zero). -/
def natBits (n : Nat) : W :=
  if h : n=0 then [] else decide (n%2=1)::natBits (n/2)
termination_by n
decreasing_by omega

theorem natBits_value (n : Nat) : value (natBits n)=n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold natBits
    by_cases h : n=0
    · simp [h,value]
    · rw [dite_eq_right h]
      show bit (decide (n%2=1))+2*value (natBits (n/2))=n
      rw [ih (n/2) (by omega)]
      have hm : n%2=0 ∨ n%2=1 := by omega
      rcases hm with hm|hm <;> simp [bit,hm] <;> omega

/-- A word of the rational constant `q` (reduced, positive denominator). -/
def ratWord (q : Rat) : W := encode (decide (q.num<0)) (natBits q.num.natAbs) (natBits q.den)

theorem ratWord_represents (q : Rat) : Represents (ratWord q) q := by
  refine ⟨_,_,_,rfl,?_,?_⟩
  · rw [natBits_value]; exact q.den_pos
  · rw [signedValue,natBits_value,natBits_value]
    by_cases hn : q.num<0
    · have e : (Int.ofNat q.num.natAbs)=(-q).num := by
        rw [Rat.neg_num,Int.ofNat_eq_natCast,← Int.natAbs_neg]
        exact Int.natAbs_of_nonneg (by omega)
      have hd : q.den=(-q).den := (Rat.neg_den q).symm
      simp only [hn,decide_true,ite_true]
      rw [e,hd,Rat.mkRat_self,Rat.neg_neg]
    · have e : (Int.ofNat q.num.natAbs)=q.num := by
        rw [Int.ofNat_eq_natCast]
        exact Int.natAbs_of_nonneg (by omega)
      simp only [hn,decide_false,Bool.false_eq_true,ite_false]
      rw [e,Rat.mkRat_self]

/-! ## Guarded field operations -/

theorem represents_neg {x : W} {q : Rat} (h : Represents x q) : Represents (ratNeg x) (-q) := by
  obtain ⟨s,n,d,rfl,hd,rfl⟩ := h
  exact ⟨!s,n,d,ratNeg_encode s n d,hd,ratNeg_value s n d⟩

/-- Total reciprocal: `ratInv` when the numerator is nonzero, the zero word otherwise. -/
def ratInvTotalW : W → W :=
  condWord SectionE.SignedRationalNormalization.nonzeroWord ratInv (constWord (encode false [] [true]))

theorem ratInvTotalW_polyTime : PolyTime ratInvTotalW :=
  condWord_polyTime _ _ _ SectionE.SignedRationalNormalization.nonzeroWord_polyTime ratInv_polyTime
    (constWord_polyTime _)

theorem represents_invTotal {x : W} {q : Rat} (h : Represents x q) :
    Represents (ratInvTotalW x) (1/q) := by
  obtain ⟨s,n,d,rfl,hd,rfl⟩ := h
  rw [ratInvTotalW,condWord_spec,SectionE.SignedRationalNormalization.nonzeroWord_spec]
  by_cases hn : 0<value n
  · have e : SectionE.SignedRationalNormalization.rawNumerator (encode s n d)=n := by
      simp [SectionE.SignedRationalNormalization.rawNumerator,encode]
    simp only [e,List.headD_cons]
    rw [ite_eq_left (by simpa using hn)]
    refine ⟨s,d,n,ratInv_encode s n d,hn,?_⟩
    rw [ratInv_value,Rat.div_def,Rat.one_mul]
  · have e : SectionE.SignedRationalNormalization.rawNumerator (encode s n d)=n := by
      simp [SectionE.SignedRationalNormalization.rawNumerator,encode]
    have hz : value n=0 := by omega
    simp only [e,List.headD_cons]
    rw [ite_eq_right (by simpa using hn)]
    have hv : signedValue s n d=0 := by
      cases s <;> simp [signedValue,hz]
    have h10 : (1:Rat)/0=0 := by rw [Rat.div_def]; simp
    rw [hv,h10]
    simpa [constWord] using represents_zero

/-! ## Circuit evaluation -/

/-- The registered evaluator of a fixed literal circuit at the represented parameter. -/
def evalW : Expr → W → W
  | .const q => constWord (ratWord q)
  | .param => fun w => w
  | .neg e => fun w => ratNeg (evalW e w)
  | .add e f => fun w => ratAdd (pairWith (evalW e) (evalW f) w)
  | .mul e f => fun w => ratMul (pairWith (evalW e) (evalW f) w)
  | .inv e => fun w => ratInvTotalW (evalW e w)

theorem evalW_polyTime (e : Expr) : PolyTime (evalW e) := by
  induction e with
  | const q => exact constWord_polyTime _
  | param => exact polyTime_id
  | neg e ih => exact polyTime_comp (g:=ratNeg) ratNeg_polyTime ih
  | add e f ihe ihf => exact polyTime_comp (g:=ratAdd) ratAdd_polyTime (pairWith_polyTime _ _ ihe ihf)
  | mul e f ihe ihf => exact polyTime_comp (g:=ratMul) ratMul_polyTime (pairWith_polyTime _ _ ihe ihf)
  | inv e ih => exact polyTime_comp (g:=ratInvTotalW) ratInvTotalW_polyTime ih

/-- **Meaning of the evaluator**: exact total value, no definedness hypothesis. -/
theorem evalW_represents (e : Expr) {w : W} {u : Rat} (hw : Represents w u) :
    Represents (evalW e w) (SectionC.PointwiseEvaluation.value u e) := by
  induction e with
  | const q => exact ratWord_represents q
  | param => exact hw
  | neg e ih => exact represents_neg ih
  | add e f ihe ihf => exact Represents.add ihe ihf
  | mul e f ihe ihf => exact Represents.mul ihe ihf
  | inv e ih => exact represents_invTotal ih

/-! ## The squeeze parameter `s = 2^-k` from a unary counter -/

theorem value_pow_word (m : Nat) :
    value (List.replicate m false++[true])=2^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    show bit false+2*value (List.replicate m false++[true])=2^(m+1)
    rw [ih,Nat.pow_succ]; simp [bit]; omega

/-- From a word of length `k`, the word `encode false [true] (0^k 1)` of `2^-k`. -/
def halfPowW (w : W) : W :=
  pairWords [false] (pairWords [true] (appendWord (pairWith (shiftW (fun _ => false)) (constWord [true]) w)))

theorem halfPowW_eq (w : W) :
    halfPowW w=encode false [true] (List.replicate w.length false++[true]) := by
  simp [halfPowW,encode,pairWith,shiftW_spec,constWord,List.map_const']

theorem halfPowW_polyTime : PolyTime halfPowW := by
  have h := polyTime_comp (g:=appendWord) appendWord_polyTime
    (pairWith_polyTime _ _ (shiftW_polyTime (fun _ => false)) (constWord_polyTime [true]))
  have h2 := pair_const_polyTime [true] _ h
  exact pair_const_polyTime [false] _ h2

theorem halfPowW_represents (w : W) :
    Represents (halfPowW w) (1/SectionC.DyadicBounds.power w.length) := by
  rw [halfPowW_eq]
  refine ⟨_,_,_,rfl,?_,?_⟩
  · rw [value_pow_word]; exact Nat.pow_pos (by decide)
  · rw [signedValue,value_pow_word]
    simp only [Bool.false_eq_true,ite_false,SectionC.DyadicBounds.power]
    have h1 : value [true]=1 := rfl
    rw [h1,Rat.mkRat_eq_div]
    simp

end ConvexUnfolding.SectionI.Reg
