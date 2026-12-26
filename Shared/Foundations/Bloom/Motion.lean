import Bloom.Foundations
import Std

namespace Bloom
abbrev Pose (n : Nat) := Fin n → Bool
def folded (n : Nat) : Pose n := fun _ => false
def flat (n : Nat) : Pose n := fun _ => true
variable {n : Nat}
def toggle (s : Pose n) (i : Fin n) : Pose n :=
  fun j => if j = i then !(s j) else s j

@[simp] theorem toggle_self (s : Pose n) (i : Fin n) : toggle (toggle s i) i = s := by
  funext j; by_cases e : j = i <;> simp [toggle,e]

structure Clock (T : Type) where
  le : T → T → Prop
  start : T
  finish : T
  rev : T → T
  first : ∀ t, le start t
  last : ∀ t, le t finish
  flip : rev start = finish
  inv : ∀ t, rev (rev t) = t
  anti : ∀ x y, le x y → le (rev y) (rev x)

variable {T M V : Type}

namespace Clock
variable (c : Clock T)

def rest (s : Pose n) : Fin n → T := fun i => if s i then c.finish else c.start

def sweep (s : Pose n) (i : Fin n) (t : T) : Fin n → T :=
  fun j => if j = i then (if s i then c.rev t else t) else c.rest s j

@[simp] theorem rev_finish : c.rev c.finish = c.start := c.flip ▸ c.inv c.start

@[simp] theorem initial (s : Pose n) (i : Fin n) : c.sweep s i c.start = c.rest s := by
  funext j; by_cases e : j = i <;> simp [sweep,rest,e,c.flip]

@[simp] theorem endpoint (s : Pose n) (i : Fin n) :
    c.sweep s i c.finish = c.rest (toggle s i) := by
  funext j; by_cases e : j = i <;> cases h : s i <;> simp [sweep,rest,toggle,e,h]

@[simp] theorem back (s : Pose n) (i : Fin n) (t : T) :
    c.sweep (toggle s i) i t = c.sweep s i (c.rev t) := by
  funext j; by_cases e : j = i <;> cases h : s i <;> simp [sweep,rest,toggle,e,h,c.inv]

end Clock

structure Motion (n : Nat) (T M V : Type) where
  clock : Clock T
  place : (Fin n → T) → M → V
  interiorPair : M → M → Prop

namespace Motion
variable (d : Motion n T M V) {s r z : Pose n} {i : Fin n}

def Touch (v : Fin n → T) (p q : M) := d.place v p = d.place v q
def Clear (v : Fin n → T) := ∀ p q, d.interiorPair p q → ¬ d.Touch v p q
def Strict (s : Pose n) (i : Fin n) :=
  Nested d.clock.le (fun t => d.Touch (d.clock.sweep s i t))
def Weak (s : Pose n) (i : Fin n) := ∀ t, d.Clear (d.clock.sweep s i t)
def Arc (legal : Pose n → Fin n → Prop) (s r : Pose n) :=
  ∃ i, r = toggle s i ∧ legal s i
def Success (legal : Pose n → Fin n → Prop) :=
  Walk (Arc legal) (folded n) (flat n)

theorem illegal_strict : ¬ d.Strict s i ↔ ∃ a b, d.clock.le a b ∧
    ∃ p q, ¬ d.Touch (d.clock.sweep s i a) p q ∧ d.Touch (d.clock.sweep s i b) p q := by
  classical
  simp [Strict,Nested,and_comm]

theorem illegal_weak : ¬ d.Weak s i ↔
    ∃ t p q, d.interiorPair p q ∧ d.Touch (d.clock.sweep s i t) p q := by
  classical
  simp [Weak,Clear]

theorem weak_reverse (h : d.Weak s i) : d.Weak (toggle s i) i := by
  intro t
  rw [Clock.back]
  exact h _

theorem strict_reverse (h : d.Strict s i) :
    d.Strict (toggle s i) i ↔ ∀ p q, d.Touch (d.clock.rest s) p q →
      d.Touch (d.clock.rest (toggle s i)) p q := by
  constructor
  · intro u p q e
    have f := u _ _ (d.clock.first d.clock.finish) p q
    simp only [Clock.endpoint,Clock.initial,toggle_self] at f
    exact f e
  · intro u a b _ p q e
    rw [Clock.back] at e ⊢
    have ini := h _ _ (d.clock.first _) p q e
    simp only [Clock.initial] at ini
    apply h _ _ (d.clock.last _)
    simp only [Clock.endpoint]
    exact u _ _ ini

theorem step_clear (h : d.Strict s i) (safe : d.Clear (d.clock.rest s)) :
    d.Weak s i := by
  intro t p q pq hit
  have h0 := h _ _ (d.clock.first t) p q hit
  simp only [Clock.initial] at h0
  exact safe p q pq h0

theorem strict_trace_weak (safe : d.Clear (d.clock.rest s)) (w : Walk (Arc d.Strict) s z) :
    Walk (Arc d.Weak) s z ∧ d.Clear (d.clock.rest z) ∧
      ∀ p q, d.Touch (d.clock.rest z) p q → d.Touch (d.clock.rest s) p q := by
  induction w with
  | stay => exact ⟨.stay _,safe,fun _ _ => id⟩
  | @step a b c e _ ih =>
    obtain ⟨i,rfl,st⟩ := e
    have weak := d.step_clear st safe
    have last := weak d.clock.finish
    rw [Clock.endpoint] at last
    obtain ⟨tail,goal,sub⟩ := ih last
    refine ⟨.step ⟨i,rfl,weak⟩ tail,goal,?_⟩
    intro p q hit
    have u := st _ _ (d.clock.first d.clock.finish) p q
    simp only [Clock.initial,Clock.endpoint] at u
    exact u (sub _ _ hit)

theorem success_weak (safe : d.Clear (d.clock.rest (folded n))) :
    Success d.Strict → Success d.Weak := fun w => (d.strict_trace_weak safe w).1

end Motion
end Bloom
