module

public import ConvexUnfolding.Machines.BinaryGammaWords
public import ConvexUnfolding.Machines.Arithmetic.BinaryGCDWords

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Literal binary-word rational records for the unchanged CUN parser.
The canonicality predicate is exactly BinaryTarget.RationalCode.Canonical,
including the sign restriction at zero, not a substitute fraction notion.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryRational

open Complexity BinaryArithmetic

structure Code where
  negative : Bool
  numerator : Word
  denominatorMinusOne : Word
deriving DecidableEq, Repr

def Code.numeric (q : Code) : BinaryTarget.RationalCode :=
  ⟨q.negative,value q.numerator,value q.denominatorMinusOne⟩

def rawParse : Word → Option (Code × Word)
  | [] => none
  | sign::bits => do
      let (n,rest) ← BinaryGamma.decode bits
      let (d,tail) ← BinaryGamma.decode rest
      some (⟨sign,n,d⟩,tail)

def parse (bits : Word) : Option (Code × Word) := do
  let (q,tail) ← rawParse bits
  if q.numeric.Canonical then some (q,tail) else none

theorem rawParse_some (bits : Word) (q : Code) (tail : Word)
    (h : rawParse bits=some (q,tail)) :
    Canonical q.numerator ∧ Canonical q.denominatorMinusOne ∧
      q.numerator.length+q.denominatorMinusOne.length+tail.length≤bits.length := by
  cases bits with
  | nil => simp [rawParse] at h
  | cons sign bs =>
    cases hn : BinaryGamma.decode bs with
    | none => simp [rawParse,hn] at h
    | some first =>
      rcases first with ⟨n,rest⟩
      cases hd : BinaryGamma.decode rest with
      | none => simp [rawParse,hn,hd] at h
      | some second =>
        rcases second with ⟨d,last⟩
        simp [rawParse,hn,hd] at h
        rcases h with ⟨rfl,rfl⟩
        have hN := BinaryGamma.decode_some bs n rest hn
        have hD := BinaryGamma.decode_some rest d last hd
        exact ⟨hN.2.1,hD.2.1,by simp only [List.length_cons]; omega⟩

/-- Exact Option refinement of the original signed canonical-rational
parser, including all failures and the untouched suffix. -/
theorem parse_numeric (bits : Word) :
    (parse bits).map (fun p => (p.1.numeric,p.2))=BinaryTarget.parseRat bits := by
  cases bits with
  | nil => rfl
  | cons sign bs =>
    cases hn : BinaryGamma.decode bs with
    | none =>
      have hN := (BinaryGamma.decode_none_iff bs).mp hn
      simp [parse,rawParse,BinaryTarget.parseRat,hn,hN]
    | some first =>
      rcases first with ⟨n,rest⟩
      have hN := (BinaryGamma.decode_some bs n rest hn).1
      cases hd : BinaryGamma.decode rest with
      | none =>
        have hD := (BinaryGamma.decode_none_iff rest).mp hd
        simp [parse,rawParse,BinaryTarget.parseRat,hn,hN,hd,hD]
      | some second =>
        rcases second with ⟨d,tail⟩
        have hD := (BinaryGamma.decode_some rest d tail hd).1
        by_cases hc : (BinaryTarget.RationalCode.mk sign (value n) (value d)).Canonical
        all_goals simp [parse,rawParse,hn,hd,BinaryTarget.parseRat,hN,hD,Code.numeric,hc]

theorem parse_none_iff (bits : Word) : parse bits=none ↔ BinaryTarget.parseRat bits=none := by
  rw [←parse_numeric]
  cases parse bits <;> simp

theorem parse_some (bits : Word) (q : Code) (tail : Word)
    (h : parse bits=some (q,tail)) :
    BinaryTarget.parseRat bits=some (q.numeric,tail) ∧ q.numeric.Canonical ∧
      Canonical q.numerator ∧ Canonical q.denominatorMinusOne ∧
      q.numerator.length+q.denominatorMinusOne.length+tail.length≤bits.length := by
  have hn := parse_numeric bits
  rw [h] at hn
  refine ⟨hn.symm,?_,?_⟩
  all_goals
    cases hr : rawParse bits with
    | none => simp [parse,hr] at h
    | some pair =>
      rcases pair with ⟨c,last⟩
      by_cases hc : c.numeric.Canonical
      · simp [parse,hr,hc] at h
        rcases h with ⟨rfl,rfl⟩
        first | exact hc | exact rawParse_some bits c last hr
      · simp [parse,hr,hc] at h

theorem canonical_zero_iff (w : Word) (hc : Canonical w) : value w=0 ↔ w=[] := by
  constructor
  · intro hz
    have hl := canonical_length_of_value_lt w 0 hc (by simp [hz])
    exact List.length_eq_zero_iff.mp (by omega)
  · intro hz
    simp [hz,value]

theorem canonical_one_iff (w : Word) (hc : Canonical w) : value w=1 ↔ w=[true] := by
  constructor
  · intro h
    have hl := canonical_length_of_value_lt w 1 hc (by simp [h])
    cases w with
    | nil => simp [value] at h
    | cons b bs =>
      have hbs : bs=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl; omega)
      subst bs
      cases b <;> simp [value,bit] at h ⊢
  · intro h
    simp [h,value,bit]

end ConvexUnfolding.TargetRuntime.BinaryRational
