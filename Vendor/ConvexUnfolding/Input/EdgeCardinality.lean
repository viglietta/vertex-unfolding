module

public import Init
import Lean.Elab.Tactic.Omega

/-!
# Exact finite edge-label coverage from injectivity and cardinality

Copyright (c) 2026 Robert D. Barish. Apache-2.0.
-/

@[expose] public section
namespace ConvexUnfolding.MaskAdapter

/-- The actual positions of true bits, listed once in increasing order. -/
def trueLabels : List Bool → List Nat
  | [] => []
  | b :: rest => (if b then [0] else []) ++ (trueLabels rest).map Nat.succ

/-- The labels are precisely the in-range positions whose mask bit is true. -/
theorem mem_trueLabels (mask : List Bool) (e : Nat) :
    e ∈ trueLabels mask ↔ e < mask.length ∧ mask.getD e false = true := by
  induction mask generalizing e with
  | nil => simp [trueLabels]
  | cons b rest ih =>
      cases e with
      | zero => cases b <;> simp [trueLabels, List.mem_map, List.getD]
      | succ e => cases b <;> simp [trueLabels, List.mem_map, List.getD, ih]

/-- The complete label list has exactly the actual number of retained bits. -/
@[simp] theorem trueLabels_length (mask : List Bool) :
    (trueLabels mask).length = mask.count true := by
  induction mask with
  | nil => rfl
  | cons b rest ih => cases b <;> simp [trueLabels, ih, Nat.add_comm]

/-- A subset of a finite list with equally many distinct elements covers it.
The proof is an explicit finite pigeonhole argument, independent of graphs. -/
theorem nodup_subset_cover {α : Type u} (chosen allLabels : List α)
    (hn : chosen.Nodup) (hs : chosen ⊆ allLabels)
    (hl : chosen.length = allLabels.length) : allLabels ⊆ chosen := by
  intro e he
  apply Classical.byContradiction
  intro hmissing
  have hn' : (e :: chosen).Nodup := List.nodup_cons.mpr ⟨hmissing, hn⟩
  have hs' : e :: chosen ⊆ allLabels := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact he
    · exact hs hx
  have hc := hn'.length_le_of_subset hs'
  simp only [List.length_cons] at hc
  omega

/-- An injective selected label list of the full retained-edge cardinality
contains every retained edge. There are no caller-selected successful states. -/
theorem edge_labels_cover (mask : List Bool) (labels : List Nat)
    (hn : labels.Nodup) (hl : labels.length = mask.count true)
    (hs : ∀ e ∈ labels, e < mask.length ∧ mask.getD e false = true) :
    ∀ e, e < mask.length → mask.getD e false = true → e ∈ labels := by
  have hsub : labels ⊆ trueLabels mask := by
    intro e he
    exact (mem_trueLabels mask e).mpr (hs e he)
  have hlen : labels.length = (trueLabels mask).length := by simpa using hl
  have hc := nodup_subset_cover labels (trueLabels mask) hn hsub hlen
  intro e he hb
  exact hc ((mem_trueLabels mask e).mpr ⟨he,hb⟩)

end ConvexUnfolding.MaskAdapter
