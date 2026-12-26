module

public import Complexity.Classes
import Lean.Elab.Tactic.Omega

/-!
# Exact fixed-length binary witnesses and unique zero padding

Copyright (c) 2026 Robert D. Barish. Apache-2.0.

All words are the actual registered `Complexity.Word`. No complexity predicate
is introduced here. `sumWords` is an executable complete binary enumeration,
and its padding theorem applies to any concrete Boolean mask checker.
-/

@[expose] public section

namespace ConvexUnfolding.CountingBridge

open Complexity

/-- Sum over all binary words of exactly `n` bits, each once. -/
def sumWords : Nat → (Word → Nat) → Nat
  | 0, f => f []
  | n + 1, f =>
      sumWords n (fun w => f (false :: w)) +
      sumWords n (fun w => f (true :: w))

/-- Exact number of accepted binary words of length `n`. -/
def countWords (n : Nat) (check : Word → Bool) : Nat :=
  sumWords n (fun w => if check w then 1 else 0)

/-- Extensionality only requires equality on the enumerated length. -/
theorem sumWords_congr (n : Nat) {f g : Word → Nat}
    (h : ∀ w, w.length = n → f w = g w) : sumWords n f = sumWords n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
      simp only [sumWords]
      congr 1
      · apply ih
        intro w hw
        exact h (false :: w) (by simp [hw])
      · apply ih
        intro w hw
        exact h (true :: w) (by simp [hw])

@[simp] theorem sumWords_zero (n : Nat) : sumWords n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumWords, ih]

/-- A single specified word occurs exactly once in the binary enumeration. -/
theorem sumWords_singleton (w : Word) (value : Nat) :
    sumWords w.length (fun v => if v = w then value else 0) = value := by
  induction w with
  | nil => simp [sumWords]
  | cons b w ih =>
      cases b <;> simp [sumWords, ih]

/-- Fixed-prefix/fixed-suffix decomposition of the complete binary sum. -/
theorem sumWords_append (m n : Nat) (f : Word → Nat) :
    sumWords (m + n) f =
      sumWords m (fun front => sumWords n (fun suffix => f (front ++ suffix))) := by
  induction m generalizing f with
  | zero => simp [sumWords]
  | succ m ih =>
      rw [Nat.succ_add]
      simp only [sumWords]
      rw [ih, ih]
      rfl

/-- Positivity of the exact sum is equivalent to an actually enumerated
positive contribution. -/
theorem sumWords_pos_iff (n : Nat) (f : Word → Nat) :
    0 < sumWords n f ↔ ∃ w : Word, w.length = n ∧ 0 < f w := by
  induction n generalizing f with
  | zero =>
      constructor
      · intro h
        exact ⟨[], rfl, h⟩
      · rintro ⟨w, hw, h⟩
        have he : w = [] := List.length_eq_zero_iff.mp hw
        simpa [he, sumWords] using h
  | succ n ih =>
      simp only [sumWords]
      constructor
      · intro h
        have hh : 0 < sumWords n (fun w => f (false :: w)) ∨
            0 < sumWords n (fun w => f (true :: w)) := by omega
        rcases hh with hh | hh
        · obtain ⟨w, hw, hf⟩ := (ih (fun w => f (false :: w))).mp hh
          exact ⟨false :: w, by simp [hw], hf⟩
        · obtain ⟨w, hw, hf⟩ := (ih (fun w => f (true :: w))).mp hh
          exact ⟨true :: w, by simp [hw], hf⟩
      · rintro ⟨w, hw, hf⟩
        cases w with
        | nil => simp at hw
        | cons b w =>
            have hl : w.length = n := by simpa using hw
            cases b with
            | false =>
                have hp := (ih (fun w => f (false :: w))).mpr ⟨w, hl, hf⟩
                omega
            | true =>
                have hp := (ih (fun w => f (true :: w))).mpr ⟨w, hl, hf⟩
                omega

/-- The exact fixed-length count has the expected existential decision support. -/
theorem countWords_pos_iff (n : Nat) (check : Word → Bool) :
    0 < countWords n check ↔ ∃ w : Word, w.length = n ∧ check w = true := by
  rw [countWords, sumWords_pos_iff]
  constructor
  · rintro ⟨w, hw, hc⟩
    refine ⟨w, hw, ?_⟩
    cases he : check w <;> simp_all
  · rintro ⟨w, hw, hc⟩
    exact ⟨w, hw, by simp [hc]⟩

/-- Canonical padding of a mask, with a declared total witness length. -/
def padMask (total : Nat) (mask : Word) : Word :=
  mask ++ List.replicate (total - mask.length) false

@[simp] theorem padMask_length (total : Nat) (mask : Word)
    (h : mask.length ≤ total) : (padMask total mask).length = total := by
  simp [padMask]
  omega

@[simp] theorem take_padMask (total : Nat) (mask : Word) :
    (padMask total mask).take mask.length = mask := by
  simp [padMask]

@[simp] theorem drop_padMask (total : Nat) (mask : Word) :
    (padMask total mask).drop mask.length = List.replicate (total - mask.length) false := by
  simp [padMask]

/-- Padding is injective on masks of the prescribed edge count. -/
theorem padMask_injective (total edgeCount : Nat) {a b : Word}
    (ha : a.length = edgeCount) (hb : b.length = edgeCount)
    (h : padMask total a = padMask total b) : a = b := by
  have ht := congrArg (List.take edgeCount) h
  have hta : (padMask total a).take edgeCount = a := by
    simpa [ha] using take_padMask total a
  have htb : (padMask total b).take edgeCount = b := by
    simpa [hb] using take_padMask total b
  rw [hta, htb] at ht
  exact ht

/-- A padded witness has exactly `total` bits and a forced zero suffix. -/
def paddedCheck (edgeCount total : Nat) (check : Word → Bool) (w : Word) : Bool :=
  decide (edgeCount ≤ total ∧ w.length = total ∧
    w.drop edgeCount = List.replicate (total - edgeCount) false) &&
      check (w.take edgeCount)

/-- Every accepted padded word is precisely the unique padding of its mask. -/
theorem paddedCheck_correct (edgeCount total : Nat) (check : Word → Bool)
    (w : Word) :
    paddedCheck edgeCount total check w = true ↔
      edgeCount ≤ total ∧ ∃ mask : Word,
        mask.length = edgeCount ∧ check mask = true ∧ w = padMask total mask := by
  simp only [paddedCheck, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨he, hw, hz⟩, hc⟩
    have hl : (w.take edgeCount).length = edgeCount := by simp [hw]; omega
    refine ⟨he, w.take edgeCount, hl, hc, ?_⟩
    rw [padMask, hl, ← hz, List.take_append_drop]
  · rintro ⟨he, mask, hm, hc, rfl⟩
    have hmle : mask.length ≤ total := by omega
    refine ⟨⟨he, padMask_length total mask hmle, ?_⟩, ?_⟩
    · simpa [← hm] using drop_padMask total mask
    · simpa [← hm] using hc

/-- The suffix equality is exactly the all-zero test used by the binary target. -/
theorem all_not_iff_replicate (w : Word) :
    w.all (fun b => !b) = true ↔ w = List.replicate w.length false := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp [ih, List.replicate_succ]

/-- Under the declared length bound, the equality-based implementation is
extensionally the actual `all-zero-suffix` target convention. -/
theorem paddedCheck_eq_all_zero (edgeCount total : Nat) (he : edgeCount ≤ total)
    (check : Word → Bool) (w : Word) (hw : w.length = total) :
    paddedCheck edgeCount total check w =
      ((w.drop edgeCount).all (fun b => !b) && check (w.take edgeCount)) := by
  have hz : (w.drop edgeCount).length = total - edgeCount := by simp [hw]
  have heq : decide (w.drop edgeCount = List.replicate (total - edgeCount) false) =
      (w.drop edgeCount).all (fun b => !b) := by
    apply Bool.eq_iff_iff.mpr
    simpa [hz] using (all_not_iff_replicate (w.drop edgeCount)).symm
  simp only [paddedCheck, he, hw, true_and]
  rw [heq]

/-- Evaluation of padding on a fixed-length prefix and suffix. -/
theorem paddedCheck_append (edgeCount total : Nat) (he : edgeCount ≤ total)
    (check : Word → Bool) (mask suffix : Word)
    (hm : mask.length = edgeCount) (hs : suffix.length = total - edgeCount) :
    paddedCheck edgeCount total check (mask ++ suffix) =
      if suffix = List.replicate (total - edgeCount) false then check mask else false := by
  have hl : (mask ++ suffix).length = total := by simp [hm, hs]; omega
  have ht : (mask ++ suffix).take edgeCount = mask := by simpa [← hm]
  have hd : (mask ++ suffix).drop edgeCount = suffix := by simpa [← hm]
  simp only [paddedCheck, he, hl, ht, hd, true_and]
  split <;> simp_all

/-- Exact multiplicity preservation: zero padding contributes no factor. -/
theorem countWords_paddedCheck (edgeCount total : Nat) (he : edgeCount ≤ total)
    (check : Word → Bool) :
    countWords total (paddedCheck edgeCount total check) = countWords edgeCount check := by
  have hb : total = edgeCount + (total - edgeCount) := by omega
  unfold countWords
  have hs := sumWords_append edgeCount (total - edgeCount)
    (fun w => if paddedCheck edgeCount total check w then 1 else 0)
  rw [← hb] at hs
  rw [hs]
  apply sumWords_congr
  intro mask hm
  have hlocal :
      sumWords (total - edgeCount)
        (fun suffix => if paddedCheck edgeCount total check (mask ++ suffix) then 1 else 0) =
      sumWords (total - edgeCount)
        (fun suffix => if suffix = List.replicate (total - edgeCount) false
          then (if check mask then 1 else 0) else 0) := by
    apply sumWords_congr
    intro suffix hs
    rw [paddedCheck_append edgeCount total he check mask suffix hm hs]
    split <;> rfl
  rw [hlocal]
  simpa using sumWords_singleton (List.replicate (total - edgeCount) false)
    (if check mask then 1 else 0)

/-- A false mask verifier has no fixed-length witnesses, including the malformed
input branch of a total target parser. -/
@[simp] theorem countWords_false (n : Nat) : countWords n (fun _ => false) = 0 := by
  simp [countWords]

end ConvexUnfolding.CountingBridge
