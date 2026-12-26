module

public import ConvexUnfolding.Formula.ParsimoniousCSP
public import Complexity.CookLevin
import Lean.Elab.Tactic.Omega

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Deterministic histories and bounded binary initial rows have no hidden
multiplicity. These proofs use the actual registered finite-row transition
system and its bounded simulation of the registered `Machine.runInput`.
-/

@[expose] public section

namespace ConvexUnfolding.MachineCounting

open Complexity Complexity.CSPSAT
open ConvexUnfolding.CountingSource

theorem tableau_cell_surjective {T w : Nat} (index : Fin ((T + 1) * (w + 1))) :
    ∃ t : Fin (T + 1), ∃ i : Fin (w + 1), Tableau.cell t i = index := by
  obtain ⟨⟨t, i⟩, h⟩ := atomIndex_surjective (d := w) index.isLt
  exact ⟨t, i, Fin.ext h⟩

theorem history_eq_historyOf {w d : Nat} (system : Tableau.System w d) (T : Nat)
    (history : Valuation ((T + 1) * (w + 1)) d)
    (h : ∀ t : Fin T, Tableau.rowAt history t.succ =
      Tableau.next system (Tableau.rowAt history t.castSucc)) :
    history = Tableau.historyOf system T (Tableau.rowAt history 0) := by
  funext index
  obtain ⟨t, i, rfl⟩ := tableau_cell_surjective index
  change Tableau.rowAt history t i = Tableau.rowAt (Tableau.historyOf system T _) t i
  rw [Tableau.historyOf_row, Tableau.rowAt_iterate_of_transitions system T history h]

def InitialFinalRow {w d : Nat} (system : Tableau.System w d) (T : Nat)
    (first last : Instance (w + 1) d) :=
  {row : Tableau.Row w d // Satisfied row first ∧
    Satisfied (Tableau.iterate system T row) last}

/-- The tableau history is uniquely determined by its first row. -/
def tableau_bijection {w d : Nat} (system : Tableau.System w d) (T : Nat)
    (first last : Instance (w + 1) d) :
    SolutionBijection (InitialFinalRow system T first last)
      {history : Valuation ((T + 1) * (w + 1)) d //
        Satisfied history (Tableau.problem system T first last)} where
  forward row := ⟨Tableau.historyOf system T row.val, by
    apply (Tableau.problem_correct system T first last _).mpr
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Tableau.historyOf_row, Fin.val_zero, Tableau.iterate] using row.property.1
    · intro t
      simp only [Tableau.historyOf_row, Fin.val_succ, Fin.val_castSucc, Tableau.iterate]
    · simpa only [Tableau.historyOf_row, Fin.val_last] using row.property.2⟩
  backward history := ⟨Tableau.rowAt history.val 0, by
    obtain ⟨hi, ht, hf⟩ := (Tableau.problem_correct system T first last history.val).mp
      history.property
    refine ⟨hi, ?_⟩
    rw [Tableau.rowAt_iterate_of_transitions system T history.val ht (Fin.last T)] at hf
    exact hf⟩
  backward_forward row := by
    apply Subtype.ext
    exact Tableau.historyOf_row system T row.val 0
  forward_backward history := by
    apply Subtype.ext
    exact (history_eq_historyOf system T history.val
      ((Tableau.problem_correct system T first last history.val).mp history.property).2.1).symm

/-- A Boolean word has a unique infinite representation by bits followed by
blanks, including its length. A trailing false bit differs from a blank. -/
theorem bit_word_getD_injective (xs ys : Word)
    (h : ∀ i, (xs.map Symbol.bit).getD i .blank =
      (ys.map Symbol.bit).getD i .blank) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys => have hz := h 0; simp at hz
  | cons a xs ih =>
    cases ys with
    | nil => have hz := h 0; simp at hz
    | cons b ys =>
      have hab : a = b := by
        have hz := h 0
        simpa using hz
      subst b
      have htail : ∀ i, (xs.map Symbol.bit).getD i .blank =
          (ys.map Symbol.bit).getD i .blank := by
        intro i
        simpa only [List.map_cons, List.getD_cons_succ] using h (i + 1)
      rw [ih ys htail]

theorem initialRow_injective (M : Machine) (width : Nat) (xs ys : Word)
    (hx : xs.length ≤ width) (hy : ys.length ≤ width)
    (h : CookLevin.initialRow M width xs = CookLevin.initialRow M width ys) : xs = ys := by
  apply bit_word_getD_injective
  intro i
  by_cases hi : i < width
  · have h' : FiniteRows.encode M width (.running (initial M xs)) =
        FiniteRows.encode M width (.running (initial M ys)) := by
      simpa only [CookLevin.initialRow, InitialWord.encode_window] using h
    have hh := congrFun h' (FiniteRows.rightSlot width ⟨i, hi⟩)
    simp only [FiniteRows.encode_right, Status.tape, initial, Tape.ofInput] at hh
    exact FiniteRows.symbolValue_injective M hh
  · simp only [List.getD, List.getElem?_eq_none (by simp; omega :
      (xs.map Symbol.bit).length ≤ i), List.getElem?_eq_none (by simp; omega :
      (ys.map Symbol.bit).length ≤ i), Option.getD_none]

def AcceptedWitness (M : Machine) (steps : Nat) (pfx : Word) (bound : Nat) :=
  {w : Word // w.length ≤ bound ∧
    ∃ tape, runInput M steps (pfx ++ w) = some (true, tape)}

def witnessRow (M : Machine) (width steps : Nat) (hwidth : 0 < width)
    (pfx : Word) (bound : Nat) (fit : pfx.length + bound ≤ width)
    (hsize : pfx.length + bound + 2 * steps ≤ width)
    (w : AcceptedWitness M steps pfx bound) :
    InitialFinalRow (CookLevin.transitionSystem M width hwidth) steps
      (InitialWord.problem M width pfx bound fit) (CookLevin.accepting M width) :=
  ⟨CookLevin.initialRow M width (pfx ++ w.val),
    (InitialWord.problem_iff M width pfx bound fit _).mpr ⟨w.val, w.property.1, rfl⟩,
    (CookLevin.iterate_initialRow_accepted_iff M width hwidth steps _ (by
      simp only [List.length_append]
      have := w.property.1
      omega)).mpr w.property.2⟩

theorem witnessRow_injective (M : Machine) (width steps : Nat) (hwidth : 0 < width)
    (pfx : Word) (bound : Nat) (fit : pfx.length + bound ≤ width)
    (hsize : pfx.length + bound + 2 * steps ≤ width)
    (a b : AcceptedWitness M steps pfx bound)
    (h : witnessRow M width steps hwidth pfx bound fit hsize a =
      witnessRow M width steps hwidth pfx bound fit hsize b) : a = b := by
  apply Subtype.ext
  have ha := a.property.1
  have hb := b.property.1
  have heq := initialRow_injective M width (pfx ++ a.val) (pfx ++ b.val)
    (by simp only [List.length_append]; omega)
    (by simp only [List.length_append]; omega) (congrArg Subtype.val h)
  exact List.append_cancel_left heq

theorem witnessRow_surjective (M : Machine) (width steps : Nat) (hwidth : 0 < width)
    (pfx : Word) (bound : Nat) (fit : pfx.length + bound ≤ width)
    (hsize : pfx.length + bound + 2 * steps ≤ width)
    (row : InitialFinalRow (CookLevin.transitionSystem M width hwidth) steps
      (InitialWord.problem M width pfx bound fit) (CookLevin.accepting M width)) :
    ∃ w : AcceptedWitness M steps pfx bound,
      witnessRow M width steps hwidth pfx bound fit hsize w = row := by
  obtain ⟨w, hw, heq⟩ := (InitialWord.problem_iff M width pfx bound fit row.val).mp row.property.1
  have hf := row.property.2
  change row.val = CookLevin.initialRow M width (pfx ++ w) at heq
  rw [heq] at hf
  have hinput : (pfx ++ w).length + 2 * steps ≤ width := by
    simp only [List.length_append]
    omega
  refine ⟨⟨w, hw,
    (CookLevin.iterate_initialRow_accepted_iff M width hwidth steps _ hinput).mp hf⟩, ?_⟩
  exact Subtype.ext heq.symm

noncomputable def witness_row_bijection (M : Machine) (width steps : Nat)
    (hwidth : 0 < width) (pfx : Word) (bound : Nat) (fit : pfx.length + bound ≤ width)
    (hsize : pfx.length + bound + 2 * steps ≤ width) :
    SolutionBijection (AcceptedWitness M steps pfx bound)
      (InitialFinalRow (CookLevin.transitionSystem M width hwidth) steps
        (InitialWord.problem M width pfx bound fit) (CookLevin.accepting M width)) where
  forward := witnessRow M width steps hwidth pfx bound fit hsize
  backward row := Classical.choose (witnessRow_surjective M width steps hwidth pfx bound fit hsize row)
  backward_forward w := by
    apply witnessRow_injective M width steps hwidth pfx bound fit hsize
    exact Classical.choose_spec (witnessRow_surjective M width steps hwidth pfx bound fit hsize _)
  forward_backward row :=
    Classical.choose_spec (witnessRow_surjective M width steps hwidth pfx bound fit hsize row)

/-- Parsimony of the unchanged registered bounded Cook--Levin formula. All
one-hot values, every tableau cell, and the initial word length are determined.
The proof ranges over the actual declared finite Boolean assignment universe. -/
noncomputable def formula_bijection (M : Machine) (width steps : Nat)
    (hwidth : 0 < width) (pfx : Word) (bound : Nat) (fit : pfx.length + bound ≤ width)
    (hsize : pfx.length + bound + 2 * steps ≤ width) :
    SolutionBijection (AcceptedWitness M steps pfx bound)
      (FiniteSatSolution (((steps + 1) * (2 * width + 1)) * (M.states + 4))
        (CookLevin.formula M width steps hwidth pfx bound fit)) :=
  bijectionTrans (witness_row_bijection M width steps hwidth pfx bound fit hsize)
    (bijectionTrans (tableau_bijection _ steps _ _) (csp_bijection _))

def compileVariables (M : Machine) (steps : Nat) (pfx : Word) (bound : Nat) : Nat :=
  ((steps + 1) * (2 * CookLevin.windowWidth steps pfx bound + 1)) * (M.states + 4)

noncomputable def compile_bijection (M : Machine) (steps : Nat) (pfx : Word) (bound : Nat) :
    SolutionBijection (AcceptedWitness M steps pfx bound)
      (FiniteSatSolution (compileVariables M steps pfx bound) (CookLevin.compile M steps pfx bound)) :=
  formula_bijection M (CookLevin.windowWidth steps pfx bound) steps
    (by unfold CookLevin.windowWidth; omega) pfx bound
    (by unfold CookLevin.windowWidth; omega) (by unfold CookLevin.windowWidth; omega)

end ConvexUnfolding.MachineCounting
