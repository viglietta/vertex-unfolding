import VertexDecision.Realization

namespace VertexDecision
open Flare

theorem ETR.Formula.quadratic.bits {V : Type} {l : ℕ} {t : ETR.Formula V}
    (h : t.quadratic l) : RealSystem.Circuit.bits l t := by
  induction t with
  | const => trivial
  | eq a b | le a b | lt a b => exact h.2.2
  | and a b ia ib | or a b ia ib => exact ⟨ia h.1,ib h.2⟩

namespace Instance
open ETR

structure Listing (P : Instance) where
  faces : List P.F
  root : P.F
  row : P.F → List P.N
  on : ∀ f, f ∈ faces
  length : faces.length = Fintype.card P.F
  members : ∀ f x, x ∈ row f ↔ P.uses f x
  arity : ∀ f, (row f).length = Flags.mass (P.uses f)

variable {P : Instance} {l : ℕ}

theorem valid.face (h : P.valid) : Nonempty P.F := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 4) h.size)
  obtain ⟨f,_⟩ := h.surface i
  exact ⟨f⟩

theorem valid.listed (h : P.valid) : Nonempty (Listing P) := by
  classical
  obtain ⟨f⟩ := h.face
  let family (g : P.F) := (Finset.univ : Finset {x : P.N // P.uses g x}).toList.map Subtype.val
  refine ⟨⟨Finset.univ.toList,f,family,by simp,by simp,?_,?_⟩⟩
  · intro g i
    simp [family]
  · intro g
    simp [family,Flags.mass]

def variableCount (f v : ℕ) := 2*f*v+f+3*f^2

def Listing.formula [DecidableEq P.F] [DecidableEq P.N] (a : P.Listing) : Test P.F P.N :=
  compile a.faces a.row P.coord a.root

theorem Listing.correct [DecidableEq P.F] [DecidableEq P.N] (a : P.Listing) (h : P.valid)
    (c : CoordBound P.coord l) {m : ℕ} (d : ∀ f, Flags.mass (P.uses f) ≤ m) :
    a.formula.size ≤ budget (Fintype.card P.F) m ∧ a.formula.quadratic (2*l+4) ∧
      ((∃ w, a.formula.eval w) ↔ P.unfolds) := by
  have uses_eq : ETR.uses a.row = P.uses := by
    funext f i
    exact propext (a.members f i)
  have sphere : PolyhedralSphere (FaceOn (spatial ∘ P.coord) P.uses) (spatial ∘ P.coord)
      (ETR.uses a.row) P.adj := by rw [uses_eq]; exact h
  rw [← a.length]
  exact ETR.upper a.faces a.row P.coord a.root sphere a.on (fun i => (a.arity i).trans_le (d i)) c

theorem upper (h : P.restricted) (c : CoordBound P.coord l) :
    Fintype.card (Names P.F P.N) = variableCount (Fintype.card P.F) (Fintype.card P.N) ∧
    ∃ t : Test P.F P.N, t.size ≤ budget (Fintype.card P.F) 18 ∧ t.quadratic (2*l+4) ∧
      ((∃ w, t.eval w) ↔ P.unfolds) := by
  classical
  obtain ⟨a⟩ := valid.listed h.1
  exact ⟨vars, a.formula,a.correct h.1 c h.2.1⟩

end Instance
end VertexDecision
