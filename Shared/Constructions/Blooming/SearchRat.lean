import Blooming.SearchNumbers
import ConvexUnfolding.Nets.Registered.SSAEval

namespace Bloom.Search.Binary.Gen
open Complexity Bridge ConvexUnfolding
open SectionE.RegisteredPairMaps SectionE.SignedRationalNormalization
open SectionI.Reg (natBits ratWord)
open SectionI.Reg4 (normW normW_polyTime normW_ratWord)
open SectionG.HullIndexing (eqNatW_spec eqNatW_polyTime)
open TargetRuntime.BinaryArithmetic (value)

variable {A : Type} {w f : A → Word} {n : A → Nat}

theorem bits_exact (k : Nat) (pos : k ≠ 0) :
    natBits k = Controller.field (k.log2+1) k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [natBits,dite_eq_right pos,Controller.field]
    congr 1
    by_cases h : 2 ≤ k
    · rw [Nat.log2_def,ite_eq_left h,ih (k/2) (by omega) (by omega)]
    · have : k = 1 := by omega
      subst k
      rw [Nat.log2_def,ite_eq_right (by decide),Controller.field]
      exact by rw [natBits,dite_eq_left (by decide)]

theorem natural_of_bits (k : Nat) :
    (if natBits k = [] then natural 0 else unary (natBits k).tail.length ++ natBits k)
      = natural k := by
  by_cases h : k = 0
  · subst k
    rw [natBits,dite_eq_left rfl,ite_eq_left rfl]
  rw [bits_exact _ h]
  have ne : Controller.field (k.log2+1) k ≠ [] := by rw [Controller.field]; simp
  rw [ite_eq_right ne,List.length_tail,Controller.length_field,Nat.add_sub_cancel,natural]

theorem Fast.natural (h : Fast w (fun x => natBits (n x))) :
    Fast w (fun x => Binary.natural (n x)) := by
  apply Fast.change ((h.eq (Fast.const [])).branch (Fast.const (Binary.natural 0))
    (h.tail.len.code.cat h))
  intro x
  simp only [decide_eq_true_eq]
  exact natural_of_bits _

theorem Fast.rational {q : A → ℚ} (h : Fast w (fun x => ratWord (q x))) :
    Fast w (fun x => Binary.rational (q x)) := by
  have first := h.call firstWord_polyTime
  have p := h.call secondWord_polyTime
  simp only [ratWord,SectionE.SignedRationalNormalization.encode,firstWord_pair,secondWord_pair] at first p
  have nr := p.call firstWord_polyTime
  have dr := p.call secondWord_polyTime
  simp only [firstWord_pair,secondWord_pair] at nr dr
  exact first.cat (nr.natural.cat dr.natural)

theorem Fast.emptyValue (h : Fast w f) : Bit w (fun x => decide (value (f x) = 0)) := by
  obtain ⟨u,t,e⟩ := h
  refine ⟨_,eqNatW_polyTime _ _ t (GateInit.const_poly []),fun x => ?_⟩
  rw [eqNatW_spec,e]
  rfl

theorem Fast.sign (h : Fast w f) : Bit w (fun x => (f x).headD false) := by
  apply Fast.change ((h.take (Len.const 1)).eq (Fast.const [true]))
  intro x
  dsimp only
  cases f x with
  | nil => rfl
  | cons b v => cases b <;> rfl

theorem bits_number (v : Word) : (number v).1 = value (bits v) := GateInit.conv _

theorem norm_ok (v : Word) :
    (if value (bits (number v.tail).2) = 0 then ratWord 0
     else normW (SectionE.SignedRationalNormalization.encode (v.headD false) (bits v.tail) (bits (number v.tail).2))) =
    ratWord (scalar v).1 := by
  simp only [scalar,bits_number]
  split
  · rename_i h
    rw [h,Int.natCast_zero,Rat.divInt_zero]
  rename_i h
  refine normW_ratWord ⟨_,_,_,rfl,Nat.pos_of_ne_zero h,?_⟩
  unfold signedValue
  cases v.headD false <;> simp only [Rat.mkRat_eq_divInt,Rat.neg_divInt, Bool.false_eq_true,ite_false, ite_true] <;> rfl

theorem Fast.scalar (h : Fast w f) :
    Fast w (fun x => Binary.rational (Binary.scalar (f x)).1) := by
  have d := h.tail.numTail.numBits
  have r := h.sign.pair (h.tail.numBits.pair d)
  apply Fast.rational
  apply Fast.change (d.emptyValue.branch (Fast.const (ratWord 0)) (r.call normW_polyTime))
  intro x
  simp only [decide_eq_true_eq]
  exact norm_ok _

end Bloom.Search.Binary.Gen
