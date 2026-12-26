import Bridge.Anchored

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for the single-cut construction. See LICENSE-Barish."

namespace Bridge.Anchored
open Complexity Complexity.StackCompiler Complexity.StackSimulation
set_option backward.isDefEq.respectTransparency false

theorem extra_push_register_run_general (capacity : Nat) (before : List (List Bool))
    (hcapacity : before.length ≤ capacity) (value : Bool)
    (right : List Symbol) (hr : ∀ a ∈ right, a ≠ .blank) (hne : right ≠ []) :
    run (pushMachine capacity value)
      (2 * ((stackPrefix before).length + 1 + right.length) + 6)
      ⟨sequenceLeft (seekMachine capacity) (insertRewindMachine (.bit value))
          ⟨before.length + 1, by change before.length + 1 < capacity + 1 + 1; omega⟩,
        ⟨[.blank,.blank], stackPrefix before ++ .sep :: right⟩⟩ =
      some (true, ⟨[.blank,.blank], stackPrefix before ++ .sep :: .bit value :: right⟩) := by
  have hseek := seek_run capacity before (by omega) [.blank,.blank] right
  have hl : ∀ a ∈ .sep :: (stackPrefix before).reverse, a ≠ .blank := by
    intro a ha
    rcases List.mem_cons.mp ha with ha | ha
    · subst a
      decide
    · exact stackPrefix_nonblank before a (by simpa using ha)
  have hins := insert_rewind_run (.bit value) (.sep :: (stackPrefix before).reverse)
    right [.blank] (by simp) hl hr
  have hnext :
      run (insertRewindMachine (.bit value))
        ((right.length + 2) + ((stackPrefix before).length + 1 + right.length + 3))
        ⟨(insertRewindMachine (.bit value)).start,
          ⟨.sep :: ((stackPrefix before).reverse ++ [.blank,.blank]), right⟩⟩ =
      some (true, ⟨[.blank,.blank], stackPrefix before ++ .sep :: .bit value :: right⟩) := by
    simpa [List.reverse_cons, List.append_assoc] using hins
  have hseq := sequence_run (seekMachine capacity) (insertRewindMachine (.bit value))
    ((stackPrefix before).length + 2)
    ((right.length + 2) + ((stackPrefix before).length + 1 + right.length + 3))
    ⟨⟨before.length + 1, by change before.length + 1 < capacity + 1 + 1; omega⟩,
      ⟨[.blank,.blank], stackPrefix before ++ .sep :: right⟩⟩
    ⟨.sep :: ((stackPrefix before).reverse ++ [.blank,.blank]), right⟩ _ hseek hne hnext
  have htime : (stackPrefix before).length + 2 +
      (right.length + 2 + ((stackPrefix before).length + 1 + right.length + 3)) =
      2 * ((stackPrefix before).length + 1 + right.length) + 6 := by omega
  rw [htime] at hseq
  exact hseq

theorem extra_delete_rewind_run (head : Symbol) (beforeCells suffix : List Symbol)
    (hp : beforeCells ≠ []) (hbeforeCells : ∀ a ∈ beforeCells, a ≠ .blank)
    (hsuffix : ∀ a ∈ suffix, a ≠ .blank) :
    run deleteRewindMachine (beforeCells.length + 4 * suffix.length + 8)
      ⟨deleteRewindMachine.start, ⟨beforeCells ++ [.blank,.blank], head :: suffix⟩⟩ =
      some (true, ⟨[.blank,.blank], beforeCells.reverse ++ suffix ++ [.blank, .blank]⟩) := by
  have hd := delete_run head (beforeCells ++ [.blank,.blank]) suffix hsuffix
  rw [← deleteMachine_start] at hd
  have hn : ∀ a ∈ suffix.reverse ++ beforeCells, a ≠ .blank := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hsuffix a (by simpa using ha)
    · exact hbeforeCells a ha
  have hne : suffix.reverse ++ beforeCells ≠ [] := by
    intro h
    exact hp (List.append_eq_nil_iff.mp h).2
  have hw := rewind_from_blank_run (suffix.reverse ++ beforeCells) [.blank] [.blank] hne hn
  have hs := sequence_run deleteMachine rewindFromBlankMachine
    (3 * suffix.length + 4) ((suffix.reverse ++ beforeCells).length + 4)
    ⟨deleteMachine.start, ⟨beforeCells ++ [.blank,.blank], head :: suffix⟩⟩
    ⟨suffix.reverse ++ (beforeCells ++ [.blank,.blank]), [.blank, .blank]⟩ _ hd (by simp)
    (by simpa only [List.append_assoc] using hw)
  have htime : (3 * suffix.length + 4) + ((suffix.reverse ++ beforeCells).length + 4) =
      beforeCells.length + 4 * suffix.length + 8 := by
    simp only [List.length_append, List.length_reverse]
    omega
  rw [htime] at hs
  simpa only [deleteRewindMachine, sequenceMachine_start, List.reverse_append, List.reverse_reverse,
    List.append_assoc] using hs

theorem extra_rewind_register_run (before : List (List Bool)) (head : Symbol)
    (right : List Symbol) (hh : head ≠ .blank) :
    run rewindMachine ((stackPrefix before).length + 4)
      ⟨rewindMachine.start,
        ⟨.sep :: ((stackPrefix before).reverse ++ [.blank,.blank]), head :: right⟩⟩ =
      some (true, ⟨[.blank,.blank], stackPrefix before ++ .sep :: head :: right⟩) := by
  have hn : ∀ a ∈ .sep :: (stackPrefix before).reverse, a ≠ .blank := by
    intro a ha
    rcases List.mem_cons.mp ha with ha | ha
    · subst a
      decide
    · exact stackPrefix_nonblank before a (by simpa using ha)
  have h := rewind_boundary_run (.sep :: (stackPrefix before).reverse) head right [.blank] hh hn
  simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc, rewindMachine] using h

theorem extra_pop_register_run (before : List (List Bool)) (bit : Bool)
    (suffix : List Symbol) (hsuffix : ∀ a ∈ suffix, a ≠ .blank) :
    run deleteRewindMachine ((stackPrefix before).length + 4 * suffix.length + 9)
      ⟨deleteRewindMachine.start,
        ⟨.sep :: ((stackPrefix before).reverse ++ [.blank,.blank]), .bit bit :: suffix⟩⟩ =
      some (true,
        ⟨[.blank,.blank], stackPrefix before ++ .sep :: (suffix ++ [.blank, .blank])⟩) := by
  have hn : ∀ a ∈ .sep :: (stackPrefix before).reverse, a ≠ .blank := by
    intro a ha
    rcases List.mem_cons.mp ha with ha | ha
    · subst a
      decide
    · exact stackPrefix_nonblank before a (by simpa using ha)
  have h := extra_delete_rewind_run (.bit bit) (.sep :: (stackPrefix before).reverse)
    suffix (by simp) hn hsuffix
  have htime : (.sep :: (stackPrefix before).reverse).length + 4 * suffix.length + 8 =
      (stackPrefix before).length + 4 * suffix.length + 9 := by
    simp only [List.length_cons, List.length_reverse]
    omega
  rw [htime] at h
  simpa only [List.reverse_cons, List.reverse_reverse, List.singleton_append,
    List.cons_append, List.append_assoc, List.nil_append] using h
end Bridge.Anchored
