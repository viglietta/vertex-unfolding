import VertexDecision.EmitProgram
import VertexDecision.InstanceUpper

namespace VertexDecision
open Flare ETR

namespace Emitter

def operations (f m : ℕ) :=
  (142*m^2+6*m+19+(35*m^2+154*m+78)*f)*f+3

theorem program_cost (f m : ℕ) : program.cost f m = operations f m := by
  simp only [program,lock,delta,gap,sq,shield,separate,attach,matchAt,ray,level,
    Arith.steps,Code.cost,operations]
  ring

theorem restricted_cost (f : ℕ) :
    operations f 18 = 14190*f^2 + 46135*f + 3 := by unfold operations; ring

variable {F V : Type} [DecidableEq F] [DecidableEq V] (p : Input F V)

def Input.generate := program.run p p.start

theorem Input.cost {m l : ℕ} (co : CoordBound p.coord l)
    (a : ∀ f, (p.row f).length ≤ m) :
    Bounded l (operations p.faces.length m) p.generate := by
  rw [← program_cost]
  exact program.bounds program_degree co a p.start

theorem Input.correct [Fintype F] (full : ∀ f, f ∈ p.faces)
    (distinct : Function.Injective (spatial ∘ p.coord)) :
    (∃ w, p.generate.1.eval w) ↔
      ∃ d : Development (FaceOn (spatial ∘ p.coord) (uses p.row)), d.connected :=
  (exists_congr (program_eval p)).trans (ETR.correct p.row p.faces full p.coord p.root rfl distinct)

def numbered (f v : ℕ) (faces : List (Fin f)) (row : Fin f → List (Fin v))
    (coord : Fin v → Point) (root : Fin f) (seed : Fin v) : Output (Fin f) (Fin v) :=
  (Input.mk faces row coord root seed).generate

end Emitter

namespace Instance
open Emitter

variable {P : Instance} {l m : ℕ}

def Listing.input (a : Listing P) (z : P.N) : Input P.F P.N :=
  ⟨a.faces,a.row,P.coord,a.root,z⟩

theorem Listing.emit [DecidableEq P.F] [DecidableEq P.N] (a : P.Listing) (z : P.N)
    (h : P.valid) (co : CoordBound P.coord l) (b : ∀ f, Flags.mass (P.uses f) ≤ m) :
    let out := (a.input z).generate
    Bounded l (operations (Fintype.card P.F) m) out ∧
    ((∃ w, out.1.eval w) ↔ P.unfolds) := by
  have uses_eq : ETR.uses a.row = P.uses := by
    funext f i
    exact propext (a.members f i)
  constructor
  · rw [← a.length]
    exact (a.input z).cost co (fun i => (a.arity i).trans_le (b i))
  · have correct := (a.input z).correct a.on h.distinct
    rw [unfolds,← uses_eq]
    exact correct

theorem uniform_upper (h : P.restricted) (c : CoordBound P.coord l) :
    Fintype.card (Names P.F P.N) = variableCount (Fintype.card P.F) (Fintype.card P.N) ∧
    ∃ t : Test P.F P.N, t.size ≤ 14190*(Fintype.card P.F)^2+46135*Fintype.card P.F+3 ∧
      t.quadratic (l+1) ∧ ((∃ w, t.eval w) ↔ P.unfolds) := by
  classical
  obtain ⟨a⟩ := valid.listed h.1
  obtain ⟨z,_⟩ := h.1.occupied a.root
  obtain ⟨⟨quad,size,time⟩,ok⟩ := a.emit z h.1 c h.2.1
  rw [restricted_cost] at time
  exact ⟨vars,_,size.trans time,quad,ok⟩

end Instance
end VertexDecision
