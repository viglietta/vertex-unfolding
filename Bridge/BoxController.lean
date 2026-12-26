import Bridge.GuardedMacros

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for the single-cut construction. See LICENSE-Barish."

namespace Bridge.Anchored
open Complexity Complexity.StackCompiler Complexity.StackSimulation
set_option backward.isDefEq.respectTransparency false
variable {cap : Nat}
theorem macro_space (P N : Machine)
    (rename : Fin (P.states + 1) → Fin (N.states + 1))
    (next : Fin (N.states + 1))
    (hcode : ∀ q a, N.code (rename q) a = continueInstruction rename next a (P.code q a))
    (fuel budget : Nat) (q : Fin (P.states + 1)) (input output actual : Tape)
    (hrun : Complexity.run P fuel ⟨q, input⟩ = some (true, output))
    (aux : Complexity.run P fuel ⟨q, extra input⟩ = some (true, extra output))
    (bound : output.size ≤ cap)
    (hi : Fits cap input actual) (ho : output.read ≠ .blank)
    (post : Bool × Tape → Prop)
    (hnext : ∀ t, Fits cap output t → HaltsWithin N budget next t post) :
    HaltsWithin N (fuel + budget) (rename q) actual post := by
  obtain ⟨actualOutput, hr, he⟩ :=
    transfer hrun aux bound hi
  obtain ⟨nextTime, result, ht, hn, hp⟩ := hnext actualOutput he
  have hne : actualOutput.right ≠ [] := by
    apply right_nonempty_of_read_ne_blank
    rw [← he.read]
    exact ho
  exact ⟨fuel + nextTime, result, by omega,
    run_continue P N rename next hcode fuel ⟨q, actual⟩ actualOutput hr hne nextTime result hn, hp⟩

theorem box_push (M : StackMachine.Machine) (q next : Fin (M.states + 1))
    (k : Fin (M.stacks + 1)) (b : Bool) (hc : M.code q = .push k b next)
    (before : List (List Bool)) (hk : before.length = k.val) (right : List Symbol)
    (hr : ∀ a ∈ right, a ≠ .blank) (hne : right ≠ [])
    (actual : Tape) (hi : Fits cap (regionTape before right) actual)
    (space : (regionTape before right).size + 1 ≤ cap)
    (budget : Nat) (post : Bool × Tape → Prop)
    (hnext : ∀ t, Fits cap (regionTape before (.bit b :: right)) t →
      HaltsWithin (compiledController M) budget ((controlEncoding M).encode (.main next)) t post) :
    HaltsWithin (compiledController M)
      ((2 * ((stackPrefix before).length + 1 + right.length) + 6 + budget) + 1)
      ((controlEncoding M).encode (.main q)) actual post := by
  have hcap : before.length ≤ M.stacks := by have := k.isLt; omega
  have hpush := push_register_run_general M.stacks before hcap b right hr hne
  have hrun : Complexity.run (pushMachine M.stacks b)
      (2 * ((stackPrefix before).length + 1 + right.length) + 6)
      ⟨pushStart M k b, regionTape before right⟩ =
      some (true, regionTape before (.bit b :: right)) := by
    simpa only [pushStart, hk, regionTape] using hpush
  have hmacro := macro_space (pushMachine M.stacks b) (compiledController M)
    (fun phase => (controlEncoding M).encode (.push next b phase))
    ((controlEncoding M).encode (.main next)) (push_code M next b)
    (2 * ((stackPrefix before).length + 1 + right.length) + 6) budget
    (pushStart M k b) (regionTape before right) (regionTape before (.bit b :: right)) actual
    hrun (by simpa [extra,Tape.pad,regionTape,pushStart,hk] using
      extra_push_register_run_general M.stacks before hcap b right hr hne)
    (by simp [regionTape,Tape.size] at space ⊢; omega) hi (by simp) post hnext
  have hneActual : actual.right ≠ [] := by
    apply right_nonempty_of_read_ne_blank
    rw [← hi.read]
    simp
  have hw : (actual.write actual.read).move .stay = actual := by
    simpa [Tape.move] using write_read_of_nonempty actual hneActual
  apply HaltsWithin.step (main_code_push M q next k b hc actual.read)
  rw [hw]
  exact hmacro

theorem box_halt (M : StackMachine.Machine) (q : Fin (M.states + 1))
    (b : Bool) (hc : M.code q = .halt b) (canonical actual : Tape)
    (hi : Fits cap canonical actual) (ht : canonical.read ≠ .blank) :
    HaltsWithin (compiledController M) 2 ((controlEncoding M).encode (.main q)) actual
      (fun result => result.1 = b ∧ Fits cap (canonical.move .right) result.2) := by
  have hcode := main_code M q actual.read
  rw [hc] at hcode
  have hw : actual.write actual.read = actual := by
    apply write_read_of_nonempty
    apply right_nonempty_of_read_ne_blank
    rw [← hi.read]
    exact ht
  apply HaltsWithin.step hcode
  rw [hw]
  refine ⟨1, (b, actual.move .right), by omega, ?_, rfl, ?_⟩
  · simp only [Complexity.run, finish_code]
  · refine ⟨hi.equiv.move .right,?_,?_⟩
    · rw [Tape.move_right_eq,Tape.move_right_eq]
      simp [hi.aligned]
    · have bound := hi.size
      obtain ⟨l,r⟩ := actual
      cases r with
      | nil => exact (ht hi.read).elim
      | cons => simp [Tape.move,Tape.size] at bound ⊢; omega

theorem box_rewind (M : StackMachine.Machine) (next : Fin (M.states + 1))
    (before : List (List Bool)) (head : Symbol) (right : List Symbol)
    (hh : head ≠ .blank) (actual : Tape)
    (hi : Fits cap (seekedTape before (head :: right)) actual)
    (space : (seekedTape before (head :: right)).size + 1 ≤ cap)
    (budget : Nat) (post : Bool × Tape → Prop)
    (hnext : ∀ t, Fits cap (regionTape before (head :: right)) t →
      HaltsWithin (compiledController M) budget ((controlEncoding M).encode (.main next)) t post) :
    HaltsWithin (compiledController M) ((stackPrefix before).length + 4 + budget)
      ((controlEncoding M).encode (.rewind next 0)) actual post := by
  exact macro_space rewindMachine (compiledController M)
    (fun phase => (controlEncoding M).encode (.rewind next phase))
    ((controlEncoding M).encode (.main next)) (rewind_code M next)
    ((stackPrefix before).length + 4) budget 0
    (seekedTape before (head :: right)) (regionTape before (head :: right)) actual
    (rewind_register_run before head right hh)
    (by simpa [extra,Tape.pad,regionTape,seekedTape,List.append_assoc] using
      extra_rewind_register_run before head right hh)
    (by simp [regionTape,seekedTape,Tape.size] at space ⊢; omega)
    hi (by simp) post hnext

theorem box_inspect_peek (M : StackMachine.Machine)
    (q e z o : Fin (M.states + 1)) (k : Fin (M.stacks + 1))
    (hc : M.code q = .peek k e z o) (before : List (List Bool))
    (head : Symbol) (right : List Symbol) (hh : head ≠ .blank)
    (actual : Tape) (hi : Fits cap (seekedTape before (head :: right)) actual)
    (space : (seekedTape before (head :: right)).size + 1 ≤ cap)
    (budget : Nat) (post : Bool × Tape → Prop)
    (hnext : ∀ t, Fits cap (regionTape before (head :: right)) t →
      HaltsWithin (compiledController M) budget
        ((controlEncoding M).encode (.main (readBranch head e z o))) t post) :
    HaltsWithin (compiledController M) (((stackPrefix before).length + 4 + budget) + 1)
      ((controlEncoding M).encode (.inspect q)) actual post := by
  have hread : actual.read = head := hi.read.symm
  have hcode := inspect_code_peek M q e z o k hc actual.read (by simpa [hread] using hh)
  rw [hread] at hcode
  have hw : (actual.write head).move .stay = actual := by
    rw [← hread]
    simpa [Tape.move] using write_read_of_nonempty actual
      (right_nonempty_of_read_ne_blank actual (by simpa [hread] using hh))
  apply HaltsWithin.step (by simpa only [hread] using hcode)
  rw [hw]
  exact box_rewind M (readBranch head e z o) before head right hh actual hi space budget post hnext

theorem box_seek (M : StackMachine.Machine) (q e z o : Fin (M.states + 1))
    (k : Fin (M.stacks + 1))
    (hc : M.code q = .pop k e z o ∨ M.code q = .peek k e z o)
    (before : List (List Bool)) (hk : before.length = k.val)
    (head : Symbol) (right : List Symbol) (hh : head ≠ .blank)
    (actual : Tape) (hi : Fits cap (regionTape before (head :: right)) actual)
    (space : (regionTape before (head :: right)).size + 1 ≤ cap)
    (budget : Nat) (post : Bool × Tape → Prop)
    (hnext : ∀ t, Fits cap (seekedTape before (head :: right)) t →
      HaltsWithin (compiledController M) budget ((controlEncoding M).encode (.inspect q)) t post) :
    HaltsWithin (compiledController M) (((stackPrefix before).length + 2 + budget) + 1)
      ((controlEncoding M).encode (.main q)) actual post := by
  have hb : before.length + 1 < M.stacks + 1 + 1 := by have := k.isLt; omega
  have hs := seek_run M.stacks before hb [.blank] (head :: right)
  have hs' : Complexity.run (seekMachine M.stacks) ((stackPrefix before).length + 2)
      ⟨⟨k.val + 1, by change k.val + 1 < M.stacks + 1 + 1; have := k.isLt; omega⟩,
        regionTape before (head :: right)⟩ =
      some (true, seekedTape before (head :: right)) := by
    simpa only [regionTape, seekedTape, hk] using hs
  have hmacro := macro_space (seekMachine M.stacks) (compiledController M)
    (fun phase => (controlEncoding M).encode (.seek q phase))
    ((controlEncoding M).encode (.inspect q)) (seek_code M q)
    ((stackPrefix before).length + 2) budget
    ⟨k.val + 1, by change k.val + 1 < M.stacks + 1 + 1; have := k.isLt; omega⟩
    (regionTape before (head :: right)) (seekedTape before (head :: right)) actual
    hs' (by simpa [extra,Tape.pad,regionTape,seekedTape,hk,List.append_assoc] using
      seek_run M.stacks before hb [.blank,.blank] (head :: right))
    (by simp [regionTape,seekedTape,Tape.size] at space ⊢; omega)
    hi hh post hnext
  have hcode : (compiledController M).code ((controlEncoding M).encode (.main q)) actual.read =
      .step actual.read .stay ((controlEncoding M).encode (.seek q
        ⟨k.val + 1, by have := k.isLt; omega⟩)) := by
    have h := main_code M q actual.read
    rcases hc with hc | hc <;> rw [hc] at h <;> exact h
  have hw : (actual.write actual.read).move .stay = actual := by
    simpa [Tape.move] using write_read_of_nonempty actual
      (right_nonempty_of_read_ne_blank actual (by rw [← hi.read]; simp))
  apply HaltsWithin.step hcode
  rw [hw]
  exact hmacro

theorem box_inspect_pop_empty (M : StackMachine.Machine)
    (q e z o : Fin (M.states + 1)) (k : Fin (M.stacks + 1))
    (hc : M.code q = .pop k e z o) (before : List (List Bool)) (right : List Symbol)
    (actual : Tape) (hi : Fits cap (seekedTape before (.sep :: right)) actual)
    (space : (seekedTape before (.sep :: right)).size + 1 ≤ cap)
    (budget : Nat) (post : Bool × Tape → Prop)
    (hnext : ∀ t, Fits cap (regionTape before (.sep :: right)) t →
      HaltsWithin (compiledController M) budget ((controlEncoding M).encode (.main e)) t post) :
    HaltsWithin (compiledController M) (((stackPrefix before).length + 4 + budget) + 1)
      ((controlEncoding M).encode (.inspect q)) actual post := by
  have hread : actual.read = .sep := hi.read.symm
  have hcode := inspect_code_pop M q e z o k hc actual.read
  rw [hread] at hcode
  have hw : (actual.write .sep).move .stay = actual := by
    rw [← hread]
    simpa [Tape.move] using write_read_of_nonempty actual
      (right_nonempty_of_read_ne_blank actual (by simp [hread]))
  have hcode' : (compiledController M).code ((controlEncoding M).encode (.inspect q)) actual.read =
      .step .sep .stay ((controlEncoding M).encode (.rewind e 0)) := by
    rw [hread]
    exact hcode
  apply HaltsWithin.step hcode'
  rw [hw]
  exact box_rewind M e before .sep right (by simp) actual hi space budget post hnext

theorem box_inspect_pop_bit (M : StackMachine.Machine)
    (q e z o : Fin (M.states + 1)) (k : Fin (M.stacks + 1))
    (hc : M.code q = .pop k e z o) (before : List (List Bool))
    (bit : Bool) (right : List Symbol) (hr : ∀ a ∈ right, a ≠ .blank)
    (actual : Tape) (hi : Fits cap (seekedTape before (.bit bit :: right)) actual)
    (space : (seekedTape before (.bit bit :: right)).size + 1 ≤ cap)
    (budget : Nat) (post : Bool × Tape → Prop)
    (hnext : ∀ t, Fits cap (regionTape before right) t →
      HaltsWithin (compiledController M) budget
        ((controlEncoding M).encode (.main (if bit then o else z))) t post) :
    HaltsWithin (compiledController M) (((stackPrefix before).length + 4 * right.length + 9 + budget) + 1)
      ((controlEncoding M).encode (.inspect q)) actual post := by
  have hpop := pop_register_run before bit right hr
  have hpop' : Complexity.run deleteRewindMachine
      ((stackPrefix before).length + 4 * right.length + 9)
      ⟨deleteRewindMachine.start, seekedTape before (.bit bit :: right)⟩ =
      some (true, regionTape before (right ++ [Symbol.blank, Symbol.blank])) := hpop
  have hpad : (regionTape before (right ++ [.blank, .blank])).Equivalent
      (regionTape before right) := by
    refine ⟨BlankEq.refl _, ?_⟩
    simpa [regionTape, List.append_assoc] using
      BlankEq.append_blanks (stackPrefix before ++ .sep :: right) 2
  have hmacro := macro_space deleteRewindMachine (compiledController M)
    (fun phase => (controlEncoding M).encode (.delete (if bit then o else z) phase))
    ((controlEncoding M).encode (.main (if bit then o else z))) (delete_code M _)
    ((stackPrefix before).length + 4 * right.length + 9) budget deleteRewindMachine.start
    (seekedTape before (.bit bit :: right)) (regionTape before (right ++ [Symbol.blank, Symbol.blank])) actual
    hpop' (by simpa [extra,Tape.pad,regionTape,seekedTape,List.append_assoc] using
      extra_pop_register_run before bit right hr)
    (by simp [regionTape,seekedTape,Tape.size] at space ⊢; omega)
    hi (by simp) post (fun t ht => hnext t ⟨hpad.symm.trans ht.equiv,ht.aligned,ht.size⟩)
  have hread : actual.read = .bit bit := hi.read.symm
  have hcode := inspect_code_pop M q e z o k hc actual.read
  rw [hread] at hcode
  have hw : (actual.write (.bit bit)).move .stay = actual := by
    rw [← hread]
    simpa [Tape.move] using write_read_of_nonempty actual
      (right_nonempty_of_read_ne_blank actual (by simp [hread]))
  have hcode' : (compiledController M).code ((controlEncoding M).encode (.inspect q)) actual.read =
      .step (.bit bit) .stay
        ((controlEncoding M).encode (.delete (if bit then o else z) deleteRewindMachine.start)) := by
    rw [hread]
    exact hcode
  apply HaltsWithin.step hcode'
  rw [hw]
  exact hmacro

theorem box_peek (M : StackMachine.Machine) (q e z o : Fin (M.states + 1))
    (k : Fin (M.stacks + 1)) (hc : M.code q = .peek k e z o)
    (before : List (List Bool)) (hk : before.length = k.val)
    (head : Symbol) (right : List Symbol) (hh : head ≠ .blank)
    (actual : Tape) (hi : Fits cap (regionTape before (head :: right)) actual)
    (space : (regionTape before (head :: right)).size + 1 ≤ cap)
    (budget : Nat) (post : Bool × Tape → Prop)
    (hnext : ∀ t, Fits cap (regionTape before (head :: right)) t →
      HaltsWithin (compiledController M) budget
        ((controlEncoding M).encode (.main (readBranch head e z o))) t post) :
    HaltsWithin (compiledController M) (2 * (stackPrefix before).length + 8 + budget)
      ((controlEncoding M).encode (.main q)) actual post := by
  have h := box_seek M q e z o k (Or.inr hc) before hk head right hh actual hi space
    (((stackPrefix before).length + 4 + budget) + 1) post (fun t ht =>
      box_inspect_peek M q e z o k hc before head right hh t ht
        (by simp [regionTape,seekedTape,Tape.size] at space ⊢; omega) budget post hnext)
  exact h.mono (by omega)

theorem box_pop_empty (M : StackMachine.Machine) (q e z o : Fin (M.states + 1))
    (k : Fin (M.stacks + 1)) (hc : M.code q = .pop k e z o)
    (before : List (List Bool)) (hk : before.length = k.val) (right : List Symbol)
    (actual : Tape) (hi : Fits cap (regionTape before (.sep :: right)) actual)
    (space : (regionTape before (.sep :: right)).size + 1 ≤ cap)
    (budget : Nat) (post : Bool × Tape → Prop)
    (hnext : ∀ t, Fits cap (regionTape before (.sep :: right)) t →
      HaltsWithin (compiledController M) budget ((controlEncoding M).encode (.main e)) t post) :
    HaltsWithin (compiledController M) (2 * (stackPrefix before).length + 8 + budget)
      ((controlEncoding M).encode (.main q)) actual post := by
  have h := box_seek M q e z o k (Or.inl hc) before hk .sep right (by simp) actual hi space
    (((stackPrefix before).length + 4 + budget) + 1) post (fun t ht =>
      box_inspect_pop_empty M q e z o k hc before right t ht
        (by simp [regionTape,seekedTape,Tape.size] at space ⊢; omega) budget post hnext)
  exact h.mono (by omega)

theorem box_pop_bit (M : StackMachine.Machine) (q e z o : Fin (M.states + 1))
    (k : Fin (M.stacks + 1)) (hc : M.code q = .pop k e z o)
    (before : List (List Bool)) (hk : before.length = k.val)
    (bit : Bool) (right : List Symbol) (hr : ∀ a ∈ right, a ≠ .blank)
    (actual : Tape) (hi : Fits cap (regionTape before (.bit bit :: right)) actual)
    (space : (regionTape before (.bit bit :: right)).size + 1 ≤ cap)
    (budget : Nat) (post : Bool × Tape → Prop)
    (hnext : ∀ t, Fits cap (regionTape before right) t →
      HaltsWithin (compiledController M) budget
        ((controlEncoding M).encode (.main (if bit then o else z))) t post) :
    HaltsWithin (compiledController M)
      (2 * (stackPrefix before).length + 4 * right.length + 13 + budget)
      ((controlEncoding M).encode (.main q)) actual post := by
  have h := box_seek M q e z o k (Or.inl hc) before hk (.bit bit) right (by simp) actual hi space
    (((stackPrefix before).length + 4 * right.length + 9 + budget) + 1) post (fun t ht =>
      box_inspect_pop_bit M q e z o k hc before bit right hr t ht
        (by simp [regionTape,seekedTape,Tape.size] at space ⊢; omega) budget post hnext)
  exact h.mono (by omega)

end Bridge.Anchored
