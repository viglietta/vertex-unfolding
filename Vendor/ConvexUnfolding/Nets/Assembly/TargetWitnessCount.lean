module

public import ConvexUnfolding.Input.BinaryTargetCounting
public import ConvexUnfolding.Machines.PositiveCounting
import Lean.Elab.Tactic.Omega

/-!
# Exact target masks in the registered bounded-witness universe

Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

The unchanged target predicate accepts only witnesses of length `3*|bits|`.
The registered counting framework enumerates every length up to its polynomial
bound, which can be `3*(|bits|+1)`. These theorems identify its exact numerical
count with the existing target count on every input, including invalid inputs.
No machine or geometric acceptance runtime is assumed or asserted here.
-/

@[expose] public section

namespace ConvexUnfolding.SectionE.TargetWitnessCount

open Complexity ConvexUnfolding.CountingBridge
open ConvexUnfolding.MachineCounting ConvexUnfolding.BinaryTarget

/-- The literal existing predicate, rather than a new length-filtered wrapper,
already forces the exact witness length. -/
theorem accepted_length (bits witness : Complexity.Word)
    (h : acceptsPadded bits witness = true) :
    witness.length = 3 * bits.length := by
  obtain ⟨m, hm, mask, hlen, _, hw⟩ :=
    (accepted_padded_unique bits witness).mp h
  rw [hw]
  exact padMask_length _ _ (by
    rw [hlen]
    exact parseMesh_edge_bound bits m hm)

/-- All additional lengths allowed by an upper-bound presentation reject. -/
theorem rejects_other_length (bits witness : Complexity.Word)
    (h : witness.length ≠ 3 * bits.length) :
    acceptsPadded bits witness = false := by
  cases he : acceptsPadded bits witness with
  | false => rfl
  | true => exact False.elim (h (accepted_length bits witness he))

/-- Every word in an entire wrong-length layer contributes zero. -/
theorem other_length_count_zero (bits : Complexity.Word) (n : Nat)
    (h : n ≠ 3 * bits.length) :
    countWords n (acceptsPadded bits) = 0 := by
  unfold countWords
  calc
    sumWords n (fun w => if acceptsPadded bits w then 1 else 0) =
        sumWords n (fun _ => 0) := by
      apply sumWords_congr
      intro w hw
      rw [rejects_other_length bits w (by omega)]
      rfl
    _ = 0 := sumWords_zero n

/-- Identity on accepted words is a bijection from the larger bounded domain
onto the exact-length domain. There is no new witness and no padding factor. -/
def bounded_exact_bijection (bits : Complexity.Word) (bound : Nat)
    (hbound : 3 * bits.length ≤ bound) :
    CountingSource.SolutionBijection
      {w : Complexity.Word // w.length ≤ bound ∧ acceptsPadded bits w = true}
      {w : Complexity.Word // w.length = 3 * bits.length ∧ acceptsPadded bits w = true} where
  forward w := ⟨w.val, accepted_length bits w.val w.property.2, w.property.2⟩
  backward w := ⟨w.val, by rw [w.property.1]; exact hbound, w.property.2⟩
  backward_forward _ := Subtype.ext rfl
  forward_backward _ := Subtype.ext rfl

/-- Every sufficiently large bounded enumeration has exactly the unchanged
target mask count. This theorem is unconditional on all target words. -/
theorem bounded_count_eq (bits : Complexity.Word) (bound : Nat)
    (hbound : 3 * bits.length ≤ bound) :
    countBounded bound (acceptsPadded bits) = BinaryTarget.count bits := by
  calc
    countBounded bound (acceptsPadded bits) =
        countWords (3 * bits.length) (acceptsPadded bits) :=
      countBounded_countWords_bijection _ _ _ _
        (bounded_exact_bijection bits bound hbound)
    _ = BinaryTarget.count bits := padded_count_eq bits

/-- The actual framework polynomial is `3*(n+1)`. Its extra three allowed
lengths have zero contribution by the target's exact existing predicate. -/
theorem framework_count_eq (bits : Complexity.Word) :
    countBounded (powerBound 3 1 bits.length) (acceptsPadded bits) =
      BinaryTarget.count bits := by
  apply bounded_count_eq
  simp only [powerBound_eq, Nat.pow_one]
  omega

/-- The target decision language has the exact corresponding bounded-witness
semantics, without asserting the still-missing verifier running time. -/
theorem language_iff_framework_witness (bits : Complexity.Word) :
    BinaryTarget.language bits ↔
      ∃ witness : Complexity.Word, witness.length ≤ powerBound 3 1 bits.length ∧
        acceptsPadded bits witness = true := by
  rw [← count_positive_iff, ← framework_count_eq, countBounded_pos_iff]

/-- Invalid mesh words have zero count at every bound, including bounds below
the prescribed witness length. Malformed inputs create no witness aliases. -/
theorem invalid_bounded_count_zero (bits : Complexity.Word) (bound : Nat)
    (h : parseMesh bits = none) :
    countBounded bound (acceptsPadded bits) = 0 := by
  have he : acceptsPadded bits = fun _ => false := by
    funext w
    simp [acceptsPadded, h]
  rw [he]
  exact countBounded_false bound

end ConvexUnfolding.SectionE.TargetWitnessCount
