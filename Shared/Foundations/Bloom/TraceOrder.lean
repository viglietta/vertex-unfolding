import Bloom.TraceCount

namespace Bloom.Trace

inductive Flag where
  | A | a | B | b | P | C | D | d | E | G
  | Z | T | R | V | Q | guard
  deriving DecidableEq, Repr

abbrev Settings := Flag → Bool

def admissible (s : Settings) : Bool :=
  !((s .A && s .B) || (s .A && s .D) || (s .A && s .b) || (s .A && s .d) ||
    (s .B && s .P) || (s .B && s .a) || (s .P && s .b) || (s .D && s .a))

def blocked (s : Settings) : Flag → Bool
  | .A =>
    (!s .a && !s .B) || (!s .B && s .b) || (!s .D && s .d) ||
    (!s .a && !s .P && !s .C) || (!s .a && !s .P && s .C)
  | .a => (!s .A && s .B) || (!s .A && s .D)
  | .B =>
    (!s .A && s .a) || (!s .A && !s .b) || (!s .b && !s .D) ||
    (!s .P && s .C && !s .E) || (!s .P && s .C && s .E)
  | .b => (s .A && !s .B) || (!s .B && s .P && !s .C) || (!s .B && s .P && s .C)
  | .P => (!s .B && s .b && !s .C) || (!s .B && s .b && s .C)
  | .D => (!s .B && !s .d) || (!s .A && s .a)
  | .d => s .A && !s .D
  | _ => false

def toggle (s : Settings) (h : Flag) : Settings := fun i => if i = h then !s i else s i

def Permitted (s t : Settings) : Prop :=
  s = t ∨ ∃ h, blocked s h = false ∧ t = toggle s h

def Opens (s t : Settings) (h : Flag) : Prop := s h = false ∧ t h = true

theorem single {s t : Settings} {h : Flag} (ok : Permitted s t) (diff : s h ≠ t h) :
    blocked s h = false ∧ t = toggle s h := by
  rcases ok with rfl | ⟨k,allowed,rfl⟩
  · contradiction
  by_cases eq : h = k
  · subst k; exact ⟨allowed,rfl⟩
  · simp [toggle,eq] at diff

set_option maxHeartbeats 600000 in
theorem first_exit {s t : Settings} (ok : Permitted s t)
    (start : admissible s = true) (stop : admissible t = false) :
    Opens s t .P ∧ s .B = true ∧ s .A = false ∧ s .a = false := by
  rcases ok with rfl | ⟨h,allowed,rfl⟩
  · simp [start] at stop
  cases h <;> simp [blocked,admissible,Opens,toggle] at * <;> grind

theorem opening_B {s t : Settings} (ok : Permitted s t) (start : admissible s = true)
    (opened : Opens s t .B) (p : s .P = false) :
    s .A = false ∧ s .a = false ∧ s .C = false := by
  obtain ⟨allowed,_⟩ := single ok (h:=.B) (by simp [opened.1,opened.2])
  simp [blocked,admissible] at *
  grind

theorem locked {s : Settings} (ok : admissible s = true) (b : s .B = true) :
    s .A = false ∧ s .a = false ∧ s .P = false := by
  simp [admissible,b] at ok
  grind

end Bloom.Trace
