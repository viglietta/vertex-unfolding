import VertexDecision.TemplateTree
import VertexDecision.Extraction

noncomputable section
namespace VertexDecision
open Flare Cap Tilt
open scoped Classical

namespace Cap.Pins
variable {U K R : Type} [Fintype R] (A : Pins U K R)

def Model (task : Prop) (bound : ℕ) :=
  (∀ u, Flags.mass (A.plates.uses u) ≤ bound) ∧
  ∃ (w : U → ℝ) (C : R → V2) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3),
    A.UprightFamily X pos Tilt.scale w ∧ (∀ d, A.congruent C (pos d)) ∧
    (A.Paper C ↔ task)

end Cap.Pins

namespace Trace.Build
open VertexDecision.Array
variable {U K : Type} [Fintype U] [Fintype K] [Nonempty U] {s : ℝ}
    {n m : ℕ}

theorem Skeleton.realize (G : Skeleton U K) (h : Tiny s) (q : ScalarQ s)
    (p : G.Proper) (a : ∀ u, (G.kind u).exact) :
    (G.kit h).pins.Model (∃ f, Installed G.kind s G.graph G.socket f) 18 := by
  obtain ⟨P,c,t,r⟩ := G.layout h q p a
  obtain ⟨i,j,f,z⟩ := r.space
  exact ⟨G.bounded h,_,_,_,_,f,z,((G.kit h).print_iff t).trans (exists_congr (G.installed h))⟩

instance mainInhabited (Q : Fin m → Equation (Fin n)) : Nonempty (Main Q) :=
  ⟨.inl ⟨.inl (0,0),Trace.base _ _ _⟩⟩

abbrev machine (Q : Fin m → Equation (Fin n)) (h : Tiny s) :=
  (skeleton Q (Scale.fourth h.1 h.sm)).kit h

theorem realize_board (Q : Fin m → Equation (Fin n)) (h : Tiny s) (q : ScalarQ s) :
    (machine Q h).pins.Model (installable Q s) 18 :=
  (skeleton Q (Scale.fourth h.1 h.sm)).realize h q (compatible Q (s^4)) (board_rational Q (q.pow 4))

theorem realize_formula {V : Type} [Fintype V] [RealSystem.Enumeration V] (t : ETR.Formula V)
    (h : Tiny s) (q : ScalarQ s) :
    let Q := (Reduction.generate t).equations
    let A := (machine Q h).pins
    A.Model (installable Q s) 18 ∧ (installable Q s → ∃ x, t.eval x) :=
  ⟨realize_board _ h q,extract_real t h⟩

end Trace.Build
end VertexDecision
