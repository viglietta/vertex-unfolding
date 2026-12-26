import Bloom.TraceWindow

namespace Bloom.Trace

def Prep (s : Settings) : Prop :=
  Active s ∧ s .C = false ∧ s .V = false

def Compute (s : Settings) : Prop :=
  Active s ∧ s .C = true ∧ s .V = false ∧ s .R = false ∧ s .Q = true ∧ s .guard = true

def StartTest (s t : Settings) : Prop := Opens s t .C ∨ Opens s t .P

def Release (s t : Settings) : Prop := Opens s t .P ∨ Opens s t .R ∨ Opens s t .V

variable {S X : Type}

def Edit (ordinary : X → Prop) (change : X → X → Prop) (a b : X) : Prop :=
  ordinary a ∧ ordinary b ∧ change a b

structure Rules (R : S → S → Prop) (view : S → View X) (side : S → Prop)
    (entry exit ordinary : X → Prop) (change : X → X → Prop) : Prop where
  rows : ∀ {x y}, R x y → Permitted (view x).flag (view y).flag
  bits : ∀ {x y}, R x y → (view x).bits = (view y).bits ∨
    ((view x).flag = (view y).flag ∧ change (view x).bits (view y).bits)
  high : ∀ {x y}, R x y → admissible (view x).flag = true →
    (view x).flag .P = false → (view x).flag .C = false →
    Opens (view x).flag (view y).flag .B → (view x).flag .V = false
  barrier : ∀ {x y}, R x y → Prep (view x).flag → ¬ Opens (view x).flag (view y).flag .V
  approach : ∀ {x y}, R x y → Prep (view x).flag → StartTest (view x).flag (view y).flag →
    (view x).flag .Q = true ∧ (view x).flag .guard = true ∧ entry (view x).bits
  overrun : ∀ {x y}, R x y → Prep (view x).flag → (view x).flag .Q = true →
    (view x).flag .guard = true → entry (view x).bits →
    (Opens (view x).flag (view y).flag .P ∨
      (Opens (view x).flag (view y).flag .C ∧ (view x).flag .R = true)) → exit (view x).bits
  enter : ∀ {x y}, R x y → Prep (view x).flag → Compute (view y).flag →
    Opens (view x).flag (view y).flag .C → entry (view x).bits → side y
  hold : ∀ {x y}, R x y → Compute (view x).flag → side x → ordinary (view x).bits →
    (view y).flag .Q = true ∧ (view y).flag .guard = true
  leave : ∀ {x y}, R x y → Compute (view x).flag → side x → ordinary (view x).bits →
    Release (view x).flag (view y).flag → exit (view x).bits
  tip : ∀ {x y}, R x y → Compute (view x).flag → side x → ordinary (view x).bits →
    Compute (view y).flag → side y
  edit : ∀ {x y}, R x y → Compute (view x).flag → side x → ordinary (view x).bits →
    Compute (view y).flag → change (view x).bits (view y).bits → ordinary (view y).bits

variable {R : S → S → Prop} {view : S → View X} {side : S → Prop}
    {entry exit ordinary : X → Prop} {change : X → X → Prop}
    (g : Rules R view side entry exit ordinary change) {x y : S}

include g

theorem Rules.unchanged {h : Flag} (e : R x y) (op : Opens (view x).flag (view y).flag h) :
    (view x).bits = (view y).bits := by
  rcases g.bits e with eq | ⟨eq,_⟩
  · exact eq
  · have p := op.1
    rw [eq,op.2] at p
    contradiction

theorem Rules.other {h k : Flag} (e : R x y) (op : Opens (view x).flag (view y).flag h)
    (ne : k ≠ h) : (view y).flag k = (view x).flag k := by
  have h := (single (g.rows e) (h:=h) (by simp [op.1,op.2])).2
  simp [h,toggle,ne]

theorem Rules.start (apart : ∀ {a}, entry a → exit a → False)
    (e : R x y) (p : Prep (view x).flag) (test : StartTest (view x).flag (view y).flag) :
    Opens (view x).flag (view y).flag .C ∧ Compute (view y).flag ∧
    entry (view y).bits ∧ side y := by
  obtain ⟨q,h,en⟩ := g.approach e p test
  have no := fun b => apart en (g.overrun e p q h en b)
  have c := test.resolve_right (fun opened => no (.inl opened))
  have r : (view x).flag .R = false := by
    cases eq : (view x).flag .R with
    | false => rfl
    | true => exact (no (.inr ⟨c,eq⟩)).elim
  have same (k : Flag) (ne : k ≠ .C) := g.other e c ne
  have active : Active (view y).flag := by
    have a := p.1.1
    have flip := (single (g.rows e) (h:=.C) (by simp [c.1,c.2])).2
    exact ⟨by simpa [admissible,flip,toggle] using a,(same .B (by decide)).trans p.1.2⟩
  have compute : Compute (view y).flag := ⟨active,c.2,
    (same .V (by decide)).trans p.2.2,(same .R (by decide)).trans r,
    (same .Q (by decide)).trans q,(same .guard (by decide)).trans h⟩
  exact ⟨c,compute,(g.unchanged e c) ▸ en,g.enter e p compute c en⟩

end Bloom.Trace
