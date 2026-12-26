import VertexDecision.TableMeaning

namespace VertexDecision.Table
open Flare ETR RealSystem

def decode (n : ℕ) (x : ℕ) : Option (Fin n) :=
  if h : x < n then some ⟨x,h⟩ else none

theorem invert {n : ℕ} (l : List (Fin n)) :
    (l.map Fin.val).filterMap (decode n) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.filterMap_cons,decode,dite_eq_left x.isLt]
    exact congrArg (x::·) ih

def read (a : Table) (h : 0 < a.rows.length ∧ 0 < a.coordinates.length) :
    Indexed a.rows.length a.coordinates.length :=
  ⟨⟨0,h.1⟩,⟨0,h.2⟩,fun i => (a.rows.get i).filterMap (decode _),a.coordinates.get⟩

def formula (a : Table) : Formula (Fin (labels a.rows.length a.coordinates.length)) :=
  if h : 0 < a.rows.length ∧ 0 < a.coordinates.length then (a.read h).formula else .const false

def steps (a : Table) :=
  if h : 0 < a.rows.length ∧ 0 < a.coordinates.length then (a.read h).steps else 1

variable {a : Table} {P : Instance} {l m : ℕ}

theorem Represents.read_ok (p : a.Represents P) :
    ∃ h, Nonempty (P.Presents (a.read h)) := by
  obtain ⟨u,eq,⟨e⟩⟩ := p
  have h : 0 < a.rows.length ∧ 0 < a.coordinates.length :=
    ⟨Nat.zero_lt_of_lt u.root.isLt,Nat.zero_lt_of_lt u.seed.isLt⟩
  have k (i) : (a.read h).row i = u.row i := by
    change (a.rows.get i).filterMap (decode _) = _
    rw [atFace u eq,invert]
  refine ⟨h,⟨⟨e.face,e.node,fun i => (atVertex u eq i).trans (e.coord i),?_,?_⟩⟩⟩
  · intro i j
    rw [k]
    exact e.uses _ _
  · intro i
    rw [k]
    exact e.length _

theorem Represents.emit (p : a.Represents P) (v : P.valid) (c : CoordBound P.coord l)
    (b : ∀ i, Flags.mass (P.uses i) ≤ m) :
    a.formula.quadratic (l+1) ∧
    a.steps ≤ 2*Emitter.operations a.rows.length m ∧
    Circuit.length a.formula ≤ labels a.rows.length a.coordinates.length +
      (l+3)*Emitter.operations a.rows.length m ∧
    ((∃ w, a.formula.eval w) ↔ a.unfolds) := by
  obtain ⟨h,⟨e⟩⟩ := p.read_ok
  rw [formula,dite_eq_left h,steps,dite_eq_left h,Represents.iff p]
  exact e.general v c b

end VertexDecision.Table
