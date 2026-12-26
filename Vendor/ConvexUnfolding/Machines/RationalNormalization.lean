module

public import ConvexUnfolding.Machines.RegisteredPairMaps
public import ConvexUnfolding.Machines.Arithmetic.RegisteredBinaryGCD
public import ConvexUnfolding.Machines.BinaryRationalWords
public import Init.Data.Rat.Lemmas

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Registered gcd reduction of an arbitrary binary numerator/denominator pair.
This is arithmetic data used after syntax decoding, not a new CUN parser.
The denominator here is the denominator itself, not denominator minus one.
Every input, including a malformed pair or zero denominator, has explicit
total output semantics. Positive denominators yield reduced canonical fields.
-/

@[expose] public section
namespace ConvexUnfolding.SectionE.RationalNormalization

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open RegisteredPairMaps

def numeratorWord (w : Word) := quotientWord (pairWith firstWord gcdWord w)
def denominatorWord (w : Word) := quotientWord (pairWith secondWord gcdWord w)
def normalizeWord : Word → Word := pairWith numeratorWord denominatorWord

theorem numeratorWord_polyTime : PolyTime numeratorWord :=
  quotientWord_polyTime.comp (pairWith_polyTime firstWord gcdWord firstWord_polyTime gcdWord_polyTime)

theorem denominatorWord_polyTime : PolyTime denominatorWord :=
  quotientWord_polyTime.comp (pairWith_polyTime secondWord gcdWord secondWord_polyTime gcdWord_polyTime)

/-- A concrete composition of the proved registered projection, duplication,
gcd, quotient and pair-output programs; no arithmetic oracle is assumed. -/
theorem normalizeWord_polyTime : PolyTime normalizeWord :=
  pairWith_polyTime numeratorWord denominatorWord numeratorWord_polyTime denominatorWord_polyTime

@[simp] theorem numeratorWord_pair (n d : Word) :
    numeratorWord (pairWords n d)=quotient n (gcdWords n d) := by
  simp [numeratorWord,pairWith,gcdWord]

@[simp] theorem denominatorWord_pair (n d : Word) :
    denominatorWord (pairWords n d)=quotient d (gcdWords n d) := by
  simp [denominatorWord,pairWith,gcdWord]

theorem normalizeWord_pair (n d : Word) :
    normalizeWord (pairWords n d)=
      pairWords (quotient n (gcdWords n d)) (quotient d (gcdWords n d)) := by
  simp [normalizeWord,pairWith]

theorem normalizeWord_decodes (w : Word) :
    StackPair.decodePair (normalizeWord w)=some (numeratorWord w,denominatorWord w) := by
  simp [normalizeWord,pairWith]

theorem normalized_values (n d : Word) :
    value (numeratorWord (pairWords n d))=value n/Nat.gcd (value n) (value d) ∧
    value (denominatorWord (pairWords n d))=value d/Nat.gcd (value n) (value d) := by
  simp [quotient_value,gcdWords_value]

theorem normalized_canonical (w : Word) :
    Canonical (numeratorWord w) ∧ Canonical (denominatorWord w) :=
  ⟨quotientWord_canonical _,quotientWord_canonical _⟩

theorem normalized_positive_denominator (n d : Word) (hd : 0<value d) :
    0<value (denominatorWord (pairWords n d)) := by
  rw [(normalized_values n d).2]
  exact Nat.div_gcd_pos_of_pos_right (value n) hd

theorem normalized_coprime (n d : Word) (hd : 0<value d) :
    Nat.gcd (value (numeratorWord (pairWords n d)))
      (value (denominatorWord (pairWords n d)))=1 := by
  rw [(normalized_values n d).1,(normalized_values n d).2]
  exact Nat.gcd_div_gcd_div_gcd_of_pos_right hd

theorem normalized_reconstructs (n d : Word) :
    value (numeratorWord (pairWords n d))*Nat.gcd (value n) (value d)=value n ∧
    value (denominatorWord (pairWords n d))*Nat.gcd (value n) (value d)=value d := by
  rw [(normalized_values n d).1,(normalized_values n d).2]
  exact ⟨Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)⟩

theorem normalized_cross_product (n d : Word) :
    value (numeratorWord (pairWords n d))*value d=
      value n*value (denominatorWord (pairWords n d)) := by
  obtain ⟨hn,hd⟩ := normalized_reconstructs n d
  calc
    value (numeratorWord (pairWords n d))*value d =
      value (numeratorWord (pairWords n d))*
        (value (denominatorWord (pairWords n d))*Nat.gcd (value n) (value d)) := by rw [hd]
    _ = (value (numeratorWord (pairWords n d))*Nat.gcd (value n) (value d))*
        value (denominatorWord (pairWords n d)) := by ac_rfl
    _ = value n*value (denominatorWord (pairWords n d)) := by rw [hn]

/-- Normalization preserves the ordinary exact rational value. -/
theorem normalized_rat_value (n d : Word) (hd : 0<value d) :
    mkRat (Int.ofNat (value (numeratorWord (pairWords n d))))
        (value (denominatorWord (pairWords n d)))=
      mkRat (Int.ofNat (value n)) (value d) := by
  apply (Rat.mkRat_eq_iff (Nat.ne_of_gt (normalized_positive_denominator n d hd))
    (Nat.ne_of_gt hd)).mpr
  simpa only [Int.ofNat_eq_natCast,Int.natCast_mul] using
    congrArg Int.ofNat (normalized_cross_product n d)

theorem normalized_zero (n d : Word) (hn : value n=0) (hd : 0<value d) :
    numeratorWord (pairWords n d)=[] ∧ denominatorWord (pairWords n d)=[true] := by
  have hc := normalized_canonical (pairWords n d)
  constructor
  · apply (BinaryRational.canonical_zero_iff _ hc.1).mp
    rw [(normalized_values n d).1,hn,Nat.zero_div]
  · apply (BinaryRational.canonical_one_iff _ hc.2).mp
    rw [(normalized_values n d).2,hn,Nat.gcd_zero_left,Nat.div_self hd]

theorem normalized_zero_denominator (n d : Word) (hd : value d=0) :
    denominatorWord (pairWords n d)=[] := by
  apply (BinaryRational.canonical_zero_iff _ (normalized_canonical _).2).mp
  rw [(normalized_values n d).2,hd,Nat.zero_div]

/-- Invalid pair framing is mapped to the explicit zero/zero data pair. -/
theorem normalizeWord_malformed (w : Word) (h : StackPair.decodePair w=none) :
    normalizeWord w=pairWords [] [] := by
  obtain ⟨hfirst,hsecond⟩ := projections_malformed w h
  have hg : gcdWord w=[] := by simp [gcdWord,PairArithmetic.wordFunction,h]
  have hq : quotient [] []=[] := by
    apply (BinaryRational.canonical_zero_iff _ (quotient_canonical _ _)).mp
    simp [quotient_value,value]
  simp [normalizeWord,pairWith,numeratorWord,denominatorWord,hfirst,hsecond,hg,hq]

theorem normalized_field_lengths (n d : Word) :
    (numeratorWord (pairWords n d)).length≤n.length+d.length+n.length ∧
    (denominatorWord (pairWords n d)).length≤n.length+d.length+d.length := by
  have hg := gcdWords_length n d (n.length+d.length) (by omega) (by omega)
  have hn := quotient_length n (gcdWords n d)
  have hd := quotient_length d (gcdWords n d)
  rw [numeratorWord_pair,denominatorWord_pair]
  omega

theorem normalizeWord_length (w : Word) : (normalizeWord w).length≤6*w.length+1 := by
  cases h : StackPair.decodePair w with
  | none => simp [normalizeWord_malformed w h,pairWords]
  | some p =>
    rcases p with ⟨n,d⟩
    have hw := (StackPair.decodePair_eq_some_iff w n d).mp h
    subst w
    obtain ⟨hn,hd⟩ := normalized_field_lengths n d
    simp only [normalizeWord,pairWith,pairWords,List.length_append,List.length_replicate,
      List.length_cons] at *
    omega

/-- Physical registered execution and a polynomial clock on all inputs.
The output is the exact framed pair of canonical fields. Positive denominators
additionally yield coprime reduced fields. -/
theorem normalization_machine_exists :
    ∃M : Machine, ∃c k : Nat, PolynomialTimeMachine M ∧
      ∀w : Word, ∃t tape, t≤powerBound c k w.length ∧
        runInput M t w=some (true,tape) ∧ tape.output=normalizeWord w := by
  obtain ⟨M,c,k,hM⟩ := normalizeWord_polyTime
  refine ⟨M,c,k,?_,hM⟩
  refine ⟨c,k,?_⟩
  intro w
  obtain ⟨t,tape,ht,hr,_⟩ := hM w
  exact ⟨t,true,tape,ht,hr⟩

end ConvexUnfolding.SectionE.RationalNormalization
