import VertexDecision.ReadTable
import VertexDecision.PolynomialOutput

namespace VertexDecision.Table
open Flare ETR RealSystem

def pointCost (x : ETR.Point) :=
  Circuit.digits x.1 + Circuit.digits x.2.1 + Circuit.digits x.2.2 + 3

def rowCost (r : List ℕ) := (r.map (fun i => i.log2 + 1)).sum + 1

def size (a : Table) :=
  a.rows.length + a.coordinates.length + (a.coordinates.map pointCost).sum +
  (a.rows.map rowCost).sum + 1

def valid (a : Table) := ∃ P, a.Represents P ∧ P.valid

def restricted (a : Table) := ∃ P, a.Represents P ∧ P.restricted

def readWork (a : Table) :=
  a.rows.length + a.coordinates.length + (a.coordinates.map pointCost).sum +
  (a.rows.map List.length).sum + 1

def work (a : Table) := a.readWork + a.steps

theorem part {V : Type} (f : V → ℕ) {l : List V} {v : V} (h : v ∈ l) :
    f v ≤ (l.map f).sum := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|e
    · exact Nat.le_add_right _ _
    exact (ih e).trans (Nat.le_add_left _ _)

theorem rowLength_le (l : List ℕ) : l.length ≤ rowCost l := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    simp only [List.length_cons,rowCost,List.map_cons,List.sum_cons] at *
    omega

theorem readWork_le (a : Table) : a.readWork ≤ a.size := by
  have h (xs : List (List ℕ)) :
      (xs.map List.length).sum ≤ (xs.map rowCost).sum := by
    induction xs with
    | nil => exact le_rfl
    | cons a t ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (rowLength_le a) ih
  exact Nat.add_le_add (Nat.add_le_add le_rfl (h _)) le_rfl

variable {a : Table} {P : Instance}

theorem Represents.coords (p : a.Represents P) : CoordBound P.coord a.size := by
  obtain ⟨u,eq,⟨e⟩⟩ := p
  intro i
  obtain ⟨x,rfl⟩ := e.node.surjective i
  have h := part pointCost (List.get_mem a.coordinates x)
  rw [atVertex u eq,e.coord] at h
  have r (z : ℤ) (hz : Circuit.digits z ≤ a.size) : |z| ≤ 2^a.size :=
    (Circuit.digits_bound z).le.trans (pow_le_pow_right₀ (by norm_num) hz)
  rw [pointCost] at h
  exact ⟨r _ (by unfold size; omega),r _ (by unfold size; omega),r _ (by unfold size; omega)⟩

theorem Represents.width (p : a.Represents P) : ∀ i, Flags.mass (P.uses i) ≤ a.size := by
  obtain ⟨u,eq,⟨e⟩⟩ := p
  intro i
  obtain ⟨x,rfl⟩ := e.face.surjective i
  have h := part List.length (List.get_mem a.rows x)
  rw [atFace u eq,List.length_map,e.length] at h
  have g := readWork_le a
  unfold readWork at g
  omega

theorem upper (h : a.valid) :
    let s := a.size
    a.formula.quadratic (s+1) ∧ a.work ≤ s + 2 * Emitter.operations s s ∧
      inputLength a.formula ≤ labels s s + (s+3)*Emitter.operations s s + 1 ∧
      (a.unfolds ↔ ∃ w, a.formula.eval w) := by
  obtain ⟨P,p,v⟩ := h
  obtain ⟨q,t,l,e⟩ := p.emit v p.coords p.width
  have f : a.rows.length ≤ a.size := by unfold size; omega
  have n : a.coordinates.length ≤ a.size := by unfold size; omega
  have op : Emitter.operations a.rows.length a.size ≤ Emitter.operations a.size a.size := by
    unfold Emitter.operations
    gcongr
  have z : labels a.rows.length a.coordinates.length ≤ labels a.size a.size := by
    unfold labels
    gcongr
  exact ⟨q,Nat.add_le_add (readWork_le a) (t.trans (Nat.mul_le_mul_left _ op)),
    Nat.add_le_add (l.trans (Nat.add_le_add z (Nat.mul_le_mul_left _ op))) le_rfl,e.symm⟩

end VertexDecision.Table
