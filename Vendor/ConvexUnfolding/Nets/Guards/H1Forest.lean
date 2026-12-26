module

public import ConvexUnfolding.Nets.Guards.Assembly
public import ConvexUnfolding.Nets.Guards.CnfGen
public import ConvexUnfolding.Nets.Guards.ForestSemantics

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# H1, combinatorial core: every rim forest of the template fires a frozen tag

Proved here (axioms: `propext`, `Classical.choice`, `Quot.sound`):
* `genAll_unsat`: the formula produced by the generator `genAll` (52,274 structural + 820
  geometric clauses over names) has no satisfying assignment. From `guard_cnf_unsat` (the frozen
  DIMACS data is unsatisfiable) and `renamed_eq_gen` (that data, renamed by the frozen variable
  table, is `genAll` literal by literal); renaming preserves truth (`clauseSat_ren`).
* `rimForest_tag`: **for every rim forest `par` of the 71-vertex template, some frozen tag
  fires**: either an edge tag `(x, y, I, O)` with `par x = y`, every `z ∈ I∖{x}` a proper
  descendant of `x` and no `z ∈ O∖{x}` a proper descendant of `x`; or a hub tag `(s, I, O)` with
  `par 3 ∈ ARC ↔ s = 2`, `I∖{3} ⊆ Z_s` and `(O∖{3}) ∩ Z_s = ∅` (`Z_s` = descendants of `3`
  through a child in sector `s`). This is the conclusion of Lemma H1.1 together with the
  combinatorial half of Lemma H1.2 of the design notes §6.1.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.H1Cert
open ConvexUnfolding.SectionI.Fib.Rup

theorem litTrue_ren (b : Nat → Bool) (c : Nat) :
    litTrue (fun v => b (varName v)) c = litTrue b (ren c) := by
  unfold litTrue ren
  have h1 : (2 * varName (c / 2) + c % 2) / 2 = varName (c / 2) := by omega
  have h2 : (2 * varName (c / 2) + c % 2) % 2 = c % 2 := by omega
  rw [h1, h2]

theorem clauseSat_ren (b : Nat → Bool) (l : List Nat) :
    clauseSat (fun v => b (varName v)) l = clauseSat b (l.map ren) := by
  unfold clauseSat
  induction l with
  | nil => rfl
  | cons c cs ih => simp only [List.any_cons, List.map_cons, litTrue_ren, ih]

/-- **The generated guard formula is unsatisfiable.** -/
theorem genAll_unsat (b : Nat → Bool) : ∃ c, c ∈ genAll ∧ clauseSat b c = false := by
  obtain ⟨i, hi, h⟩ := guard_cnf_unsat (fun v => b (varName v))
  refine ⟨renClause i, ?_, ?_⟩
  · rw [← renamed_eq_gen]
    exact List.mem_map.mpr ⟨i, List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa [numCnf] using hi⟩, rfl⟩
  · rw [renClause, ← clauseSat_ren]; exact h

/-- **H1, combinatorial core.** Every rim forest of the template fires an edge tag or a hub tag. -/
theorem rimForest_tag (par : Nat → Nat) (hF : IsRimForest par) :
    (∃ t, t ∈ edgeTags ∧ par t.1 = t.2.1 ∧ (∀ z ∈ members t.2.2.1 t.1, Anc par t.1 z) ∧
        (∀ z ∈ members t.2.2.2 t.1, ¬ Anc par t.1 z)) ∨
    (∃ t, t ∈ hubTags ∧ arcB (par 3) = !(t.1 == 1) ∧ (∀ z ∈ members t.2.1 3, Sec par t.1 z) ∧
        (∀ z ∈ members t.2.2 3, ¬ Sec par t.1 z)) := by
  obtain ⟨c, hc, hf⟩ := genAll_unsat (forestAsg par)
  rw [genAll, List.mem_append] at hc
  rcases hc with hc | hc
  · rw [forest_struct_sat hF c hc] at hf; exact absurd hf (by decide)
  · rw [genGeo, List.mem_append, List.mem_map, List.mem_map] at hc
    rcases hc with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · have hb := edgeTags_bounds t ht
      exact Or.inl ⟨t, ht, (edgeClause_false_iff t hb.1 (by omega)).mp hf⟩
    · exact Or.inr ⟨t, ht, (hubClause_false_iff t (hubTags_bounds t ht)).mp hf⟩

end ConvexUnfolding.SectionI.H1Cert
