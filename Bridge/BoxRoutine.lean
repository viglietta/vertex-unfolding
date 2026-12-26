import Bridge.BoxSimulation
import Bridge.GateBit

namespace Bridge.Anchored
open Complexity

def home (x : Word) := StackInit.initialTape 2 x
def done (x : Word) := (home x).move .right

theorem home_eq (x : Word) : StackEncoding.homeTape (TapeToStacks.regs x [] []) = home x := by
  let s : StackMachine.Machine := ⟨2,0,0,fun _ => .halt true⟩
  have eq : (StackMachine.initial s x).registers = TapeToStacks.regs x [] [] := by
    funext j
    simp [StackMachine.initial,TapeToStacks.regs]
  have orig := StackEncoding.homeTape_initial s x
  rw [eq] at orig
  exact orig

structure Routine (f : Word → Word) where
  D : Machine
  bound : Nat → Nat
  poly : PolynomialBound bound
  enough : ∀ n, n+5 ≤ bound n
  works : ∀ w cap t, bound w.length ≤ cap → Fits cap (home w) t →
    ∃ n u, run D n ⟨D.start,t⟩ = some (true,u) ∧ Fits cap (done (f w)) u

theorem compile_routine {f : Word → Word} (fast : PolyTime f) : Nonempty (Routine f) := by
  obtain ⟨R⟩ := GateBit.routine fast
  let S := StackProgram.compile R.program R.encoding
  refine ⟨⟨StackSimulation.compiledController S,
    fun n => 3*(n + R.cost n + 1) + 3,
    ((PolynomialBound.constant 3).mul
      ((PolynomialBound.identity.add R.bound).add (PolynomialBound.constant 1))).add
      (PolynomialBound.constant 3),fun n => by omega,?_⟩⟩
  intro w cap t lim fit
  obtain ⟨n,le,step⟩ := R.clean w
  let c : StackMachine.Config S := ⟨S.start,TapeToStacks.regs w [] []⟩
  have room : StackSimulation.Room c.registers n (w.length + R.cost w.length) := by
    intro j
    change (TapeToStacks.regs w [] [] j).length + n ≤ _
    rcases TapeToStacks.fin_three_cases j with rfl | rfl | rfl <;> simp <;> omega
  have start : Fits cap (StackEncoding.homeTape c.registers) t := by
    change Fits cap (StackEncoding.homeTape (TapeToStacks.regs w [] [])) t
    rwa [home_eq]
  have sim := simulate S n c (true,TapeToStacks.regs (f w) [] [])
    (StackProgram.compile_exec R.encoding step) _ cap lim room t start
  obtain ⟨k,⟨b,u⟩,_,r,h⟩ := sim
  have bi : b = true := h.1
  subst b
  refine ⟨k,u,r,?_⟩
  have endAt : Fits cap ((StackEncoding.homeTape (TapeToStacks.regs (f w) [] [])).move .right) u :=
    h.2
  rwa [home_eq] at endAt

theorem Fits.nonblank {cap : Nat} {x : Word} {t : Tape} (h : Fits cap (done x) t) :
    t.right ≠ [] := by
  apply StackSimulation.right_nonempty_of_read_ne_blank
  rw [← h.read]
  cases x <;> simp [done,home,StackInit.initialTape,Tape.move,Tape.read]

theorem Fits.rewind {cap : Nat} {x : Word} {t : Tape} (h : Fits cap (done x) t) :
    Fits cap (home x) (t.move .left) := by
  have aligned := h.aligned
  change 2 = t.left.length at aligned
  refine ⟨?_,?_,?_⟩
  · exact h.equiv.move .left
  · rw [Tape.move_left_eq]
    change 1 = (t.left.drop 1).length
    simp [← aligned]
  · rw [Tape.move_left_eq]
    have size := h.size
    simp [Tape.size,← aligned] at size ⊢
    omega

theorem start (x : Word) {cap : Nat} (bound : x.length + 5 ≤ cap) :
    Fits cap (home x) (home x) :=
  ⟨Tape.Equivalent.refl _,rfl,by simpa [home,StackInit.initialTape,Tape.size,Nat.add_assoc,
    Nat.add_left_comm,Nat.add_comm] using bound⟩

end Bridge.Anchored
