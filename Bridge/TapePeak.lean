import Bridge.Space

namespace Bridge.TapeSpace

open Complexity

theorem write_mono (t : Tape) (a : Symbol) : t.size ≤ (t.write a).size := by
  simp [Tape.write, Tape.size]
  omega

theorem move_mono (t : Tape) (d : Move) : t.size ≤ (t.move d).size := by
  obtain ⟨l,r⟩ := t
  cases d with
  | stay => exact Nat.le_refl _
  | left => cases l <;> simp [Tape.move, Tape.size] <;> omega
  | right => cases r <;> simp [Tape.move, Tape.size] <;> omega

theorem tick_mono (D : Machine) (s : Status D) :
    s.tape.size ≤ (tick D s).tape.size := by
  cases s with
  | halted => exact Nat.le_refl _
  | running c =>
    cases code : D.code c.state c.tape.read with
    | halt b => simp [tick, step, code, Status.tape]
    | step a d q =>
      simpa only [tick, step, code, Status.tape] using
        Nat.le_trans (write_mono c.tape a) (move_mono (c.tape.write a) d)

theorem evolve_mono (D : Machine) (s : Status D) {i j : Nat} (le : i ≤ j) :
    (evolve D i s).tape.size ≤ (evolve D j s).tape.size := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [← Nat.add_assoc, evolve_succ_eq_tick]
    exact Nat.le_trans ih (tick_mono _ _)

variable {D : Machine} {w : Word} {n : Nat} {b : Bool} {t : Tape}

theorem from_final (ok : runInput D n w = some (b,t)) (j : Nat) :
    (evolve D j (.running (initial D w))).tape.size ≤ t.size := by
  have done := (evolve_running_halted_iff D n (initial D w) b t).mpr ok
  rcases Nat.le_total j n with before | after
  · have le := evolve_mono D (.running (initial D w)) before
    rw [done] at le
    exact le
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le after
    rw [evolve_add, done, evolve_halted]
    exact Nat.le_refl _

theorem result (ok : runInput D n w = some (b,t)) : Accepts D w ↔ b = true := by
  constructor
  · rintro ⟨m,u,acc⟩
    exact congrArg Prod.fst (run_deterministic D (initial D w) ok acc)
  · rintro rfl
    exact ⟨n,t,ok⟩

theorem final_iff (D : Machine) :
    PolynomialSpaceMachine D ↔
      ∃ p, PolynomialBound p ∧ ∀ w : Word, ∃ n b t,
        runInput D n w = some (b,t) ∧ t.size ≤ p w.length := by
  constructor
  · rintro ⟨halts,p,poly,space⟩
    refine ⟨p,poly,?_⟩
    intro w
    obtain ⟨n,b,t,ok⟩ := halts w
    have le := space w n
    rw [(evolve_running_halted_iff D n (initial D w) b t).mpr ok] at le
    exact ⟨n,b,t,ok,le⟩
  · rintro ⟨p,poly,halts⟩
    constructor
    · intro w
      obtain ⟨n,b,t,ok,_⟩ := halts w
      exact ⟨n,b,t,ok⟩
    · refine ⟨p,poly,?_⟩
      intro w j
      obtain ⟨n,b,t,ok,le⟩ := halts w
      exact Nat.le_trans (from_final ok j) le

end Bridge.TapeSpace
