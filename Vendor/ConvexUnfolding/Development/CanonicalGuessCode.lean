module

public import ConvexUnfolding.Util.FiniteCounting
public import Complexity.NTM.Guesser
import Lean.Elab.Tactic.Omega

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Unique fixed-length guesses for certificates of every length up to the bound.
The registered decision guesser uses two guessed bits per certificate bit;
this module imposes the unique zero suffix needed for counting parsimony.
-/

@[expose] public section

namespace ConvexUnfolding.MachineCounting

open Complexity
open ConvexUnfolding.CountingSource ConvexUnfolding.CountingBridge

def canonicalCode : Word → Bool
  | [] => true
  | false :: rest => rest.all (fun b => !b)
  | [true] => false
  | true :: _ :: rest => canonicalCode rest

def paddedCode (bound : Nat) (w : Word) : Word :=
  NTM.encodeW w ++ List.replicate (2 * bound - 2 * w.length) false

theorem canonicalCode_replicate (n : Nat) : canonicalCode (List.replicate n false) = true := by
  cases n <;> simp [canonicalCode, List.replicate_succ]

theorem canonicalCode_encodeW (w : Word) (n : Nat) :
    canonicalCode (NTM.encodeW w ++ List.replicate n false) = true := by
  induction w with
  | nil => exact canonicalCode_replicate n
  | cons b w ih => simpa [NTM.encodeW, canonicalCode] using ih

theorem canonicalCode_eq (g : Word) (hg : canonicalCode g = true) :
    g = NTM.encodeW (NTM.decodeW g) ++
      List.replicate (g.length - 2 * (NTM.decodeW g).length) false := by
  match g with
  | [] => rfl
  | false :: rest =>
    have hr : rest = List.replicate rest.length false :=
      (all_not_iff_replicate rest).mp hg
    simpa [NTM.decodeW, NTM.encodeW, List.replicate_succ] using congrArg (false :: ·) hr
  | [true] => simp [canonicalCode] at hg
  | true :: b :: rest =>
    have hr := canonicalCode_eq rest hg
    have hlen := NTM.decodeW_length rest
    simp only [NTM.decodeW, NTM.encodeW, List.cons_append, List.length_cons]
    have he : rest.length + 1 + 1 - 2 * ((NTM.decodeW rest).length + 1) =
        rest.length - 2 * (NTM.decodeW rest).length := by omega
    rw [he, ← hr]

@[simp] theorem paddedCode_length (bound : Nat) (w : Word) (hw : w.length ≤ bound) :
    (paddedCode bound w).length = 2 * bound := by
  simp [paddedCode]
  omega

@[simp] theorem paddedCode_decode (bound : Nat) (w : Word) :
    NTM.decodeW (paddedCode bound w) = w := NTM.decodeW_encodeW w _

@[simp] theorem paddedCode_canonical (bound : Nat) (w : Word) :
    canonicalCode (paddedCode bound w) = true := canonicalCode_encodeW w _

def encoded_witness_bijection (bound : Nat) (check : Word → Bool) :
    SolutionBijection {w : Word // w.length ≤ bound ∧ check w = true}
      {g : Word // g.length = 2 * bound ∧
        (canonicalCode g && check (NTM.decodeW g)) = true} where
  forward w := ⟨paddedCode bound w.val, paddedCode_length bound w.val w.property.1, by
    simp [w.property.2]⟩
  backward g := ⟨NTM.decodeW g.val, by
    have hlen := NTM.decodeW_length g.val
    have hg := g.property.1
    omega, by
    have h : canonicalCode g.val = true ∧ check (NTM.decodeW g.val) = true := by
      simpa only [Bool.and_eq_true] using g.property.2
    exact h.2⟩
  backward_forward w := Subtype.ext (paddedCode_decode bound w.val)
  forward_backward g := by
    apply Subtype.ext
    have h : canonicalCode g.val = true ∧ check (NTM.decodeW g.val) = true := by
      simpa only [Bool.and_eq_true] using g.property.2
    have hg : canonicalCode g.val = true := h.1
    have he := canonicalCode_eq g.val hg
    simpa only [paddedCode, g.property.1] using he.symm

theorem countWords_canonicalCode (bound : Nat) (check : Word → Bool) :
    countWords (2 * bound) (fun g => canonicalCode g && check (NTM.decodeW g)) =
      countBounded bound check :=
  (countBounded_countWords_bijection _ _ _ _ (encoded_witness_bijection bound check)).symm

end ConvexUnfolding.MachineCounting
