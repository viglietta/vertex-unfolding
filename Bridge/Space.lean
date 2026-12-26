import Complexity.BoundedExecution
import Complexity.Classes
import Complexity.PolynomialBound

namespace Bridge.TapeSpace
open Complexity

def Fits (M : Machine) (p : Nat → Nat) : Prop :=
  ∀ (w : Word) (t : Nat), (evolve M t (.running (initial M w))).tape.size ≤ p w.length

def PolynomialSpaceMachine (M : Machine) : Prop :=
  (∀ w : Word, ∃ t b tape, runInput M t w = some (b,tape)) ∧
  ∃ p, PolynomialBound p ∧ Fits M p

def InPSPACE (L : Language) : Prop :=
  ∃ M : Machine, PolynomialSpaceMachine M ∧ ∀ w, L w ↔ Accepts M w

theorem space_from_halt {M : Machine} {w : Word} {u : Nat} {b : Bool} {tape : Tape}
    (halt : runInput M u w = some (b,tape)) (t : Nat) :
    (evolve M t (.running (initial M w))).tape.size ≤ w.length + 2 * u := by
  rcases Nat.le_total t u with h | h
  · exact Nat.le_trans (evolve_initial_size_le M t w) (by omega)
  · have done := (evolve_running_halted_iff M u (initial M w) b tape).mpr halt
    have endSize := evolve_initial_size_le M u w
    rw [done] at endSize
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [evolve_add, done, evolve_halted]
    exact endSize

theorem of_time {M : Machine} (hp : PolynomialTimeMachine M) :
    PolynomialSpaceMachine M := by
  obtain ⟨c,k,halts⟩ := hp
  constructor
  · intro w
    obtain ⟨u,b,tape,_,h⟩ := halts w
    exact ⟨u,b,tape,h⟩
  · refine ⟨_, PolynomialBound.identity.add
      ((PolynomialBound.constant 2).mul (PolynomialBound.power c k)), ?_⟩
    intro w t
    obtain ⟨u,b,tape,budget,h⟩ := halts w
    exact Nat.le_trans (space_from_halt h t)
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 budget) _)

theorem of_inP {L : Language} (hp : InP L) : InPSPACE L := by
  obtain ⟨M,time,spec⟩ := hp
  exact ⟨M,of_time time,spec⟩

theorem power_width {M : Machine} (hp : PolynomialSpaceMachine M) :
    ∃ c k, Fits M (powerBound c k) := by
  obtain ⟨p,⟨c,k,hp⟩,fits⟩ := hp.2
  exact ⟨c,k,fun w t => Nat.le_trans (fits w t) (hp w.length)⟩

theorem window_equiv {M : Machine} {s s' : Status M} {width n : Nat}
    (h : s.Equivalent s')
    (fit : ∀ i ≤ n, (evolve M i s').tape.size ≤ width) :
    (evolveWindow M width n s).Equivalent (evolve M n s') := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [evolveWindow_succ_eq_tickWindow, evolve_succ_eq_tick]
    apply Status.Equivalent.window (tick_equivalent M _ _ (ih fun i hi =>
      fit i (Nat.le_succ_of_le hi)))
    rw [← evolve_succ_eq_tick]
    exact fit (n+1) (Nat.le_refl _)

theorem boundedRun_accepted_iff_of_fits {M : Machine} {p : Nat → Nat}
    (h : Fits M p) (n : Nat) (w : Word) :
    (boundedRun M (p w.length) n w).Accepted ↔ ∃ t, runInput M n w = some (true,t) := by
  let s : Status M := .running (initial M w)
  have init : (s.window (p w.length)).Equivalent s :=
    (Status.Equivalent.refl M s).window _ (h w 0)
  have sim := window_equiv (n := n) init (fun i _ => h w i)
  exact sim.accepted.trans (evolve_accepted_iff M n (initial M w))

theorem accepts_iff_window {M : Machine} {p : Nat → Nat} (h : Fits M p) (w : Word) :
    Accepts M w ↔ ∃ n, (boundedRun M (p w.length) n w).Accepted :=
  exists_congr fun n => (boundedRun_accepted_iff_of_fits h n w).symm

end Bridge.TapeSpace
