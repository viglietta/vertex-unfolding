module

public import ConvexUnfolding.Machines.Arithmetic.BinaryTrimWords

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Binary-valued semantics for the unchanged CUN-v1 Elias-gamma parser.
Only the number of payload bits is a counter. The decoded numerical value
is built by binary cons operations, then decremented and canonically trimmed.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryGamma

open Complexity BinaryArithmetic

def readBinary : Nat → Word → Word → Option (Word × Word)
  | 0,acc,bits => some (acc,bits)
  | _+1,_,[] => none
  | k+1,acc,b::bs => readBinary k (b::acc) bs

def scanBinary (zeros : Nat) : Word → Option (Word × Word)
  | [] => none
  | false::bs => scanBinary (zeros+1) bs
  | true::bs => readBinary zeros [true] bs

def decrement (w : Word) := trim (subtract w [true])
def decode (bits : Word) : Option (Word × Word) :=
  (scanBinary 0 bits).map (fun p => (decrement p.1,p.2))

def numeric (p : Word × Word) := (value p.1,p.2)

theorem decrement_value (w : Word) : value (decrement w)=value w-1 := by
  simp [decrement,trim_value,subtract_value,value,bit]

theorem decrement_length (w : Word) : (decrement w).length≤w.length := by
  apply trim_length_of_value_lt
  rw [subtract_value]
  exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (value_lt_pow_length w)

theorem decrement_canonical (w : Word) : Canonical (decrement w) := trim_canonical _

theorem readBinary_numeric (k : Nat) (acc bits : Word) :
    (readBinary k acc bits).map numeric=BinaryTarget.readBits k (value acc) bits := by
  induction k generalizing acc bits with
  | zero => rfl
  | succ k ih =>
    cases bits with
    | nil => rfl
    | cons b bs =>
      simpa [readBinary,BinaryTarget.readBits,value,bit,BinaryTarget.bitValue,Nat.add_comm]
        using ih (b::acc) bs

theorem scanBinary_numeric (zeros : Nat) (bits : Word) :
    (scanBinary zeros bits).map (fun p => (value p.1-1,p.2))=BinaryTarget.scanNat zeros bits := by
  induction bits generalizing zeros with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · exact ih (zeros+1)
    · have hh := congrArg (Option.map (fun p : Nat × Word => (p.1-1,p.2)))
        (readBinary_numeric zeros [true] bs)
      simpa [scanBinary,BinaryTarget.scanNat,Option.map_map,numeric,value,bit,Function.comp_def] using hh

/-- Exact refinement of the existing total CUN parser, including zero,
truncated words, and the unconsumed suffix. -/
theorem decode_numeric (bits : Word) : (decode bits).map numeric=BinaryTarget.parseNat bits := by
  simpa [decode,numeric,Option.map_map,Function.comp_def,decrement_value,BinaryTarget.parseNat]
    using scanBinary_numeric 0 bits

theorem readBinary_lengths (k : Nat) (acc bits out tail : Word)
    (h : readBinary k acc bits=some (out,tail)) :
    out.length=acc.length+k ∧ tail.length+k=bits.length := by
  induction k generalizing acc bits out tail with
  | zero =>
    simp only [readBinary,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simp
  | succ k ih =>
    cases bits with
    | nil => simp [readBinary] at h
    | cons b bs =>
      obtain ⟨ho,ht⟩ := ih (b::acc) bs out tail h
      simp only [List.length_cons] at ho ⊢
      constructor <;> omega

theorem scanBinary_lengths (zeros : Nat) (bits out tail : Word)
    (h : scanBinary zeros bits=some (out,tail)) : out.length+tail.length≤bits.length := by
  induction bits generalizing zeros with
  | nil => simp [scanBinary] at h
  | cons b bs ih =>
    cases b
    · have hh := ih (zeros+1) h
      simp only [List.length_cons]
      omega
    · obtain ⟨ho,ht⟩ := readBinary_lengths zeros [true] bs out tail h
      simp only [List.length_cons,List.length_nil] at ho ⊢
      omega

theorem decode_some (bits out tail : Word) (h : decode bits=some (out,tail)) :
    BinaryTarget.parseNat bits=some (value out,tail) ∧ Canonical out ∧
      out.length+tail.length≤bits.length := by
  have hn := decode_numeric bits
  rw [h] at hn
  refine ⟨hn.symm,?_,?_⟩
  all_goals
    cases hs : scanBinary 0 bits with
    | none => simp [decode,hs] at h
    | some pair =>
      rcases pair with ⟨raw,rest⟩
      simp only [decode,hs,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      first
      | exact decrement_canonical raw
      | have hl := scanBinary_lengths 0 bits raw rest hs
        have hd := decrement_length raw
        omega

theorem decode_none_iff (bits : Word) : decode bits=none ↔ BinaryTarget.parseNat bits=none := by
  rw [←decode_numeric]
  cases decode bits <;> simp

end ConvexUnfolding.TargetRuntime.BinaryGamma
