import VertexDecision.Unpinned
import VertexDecision.RootChoice

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Cap Tilt VertexDecision.Array
open scoped Classical
variable {s : ℝ} {n m : ℕ}

theorem prepared_formula {V : Type} [Fintype V] [RealSystem.Enumeration V] (t : ETR.Formula V)
    (h : Tiny s) (q : ScalarQ s) :
    let Q := (Reduction.generate t).equations
    let A := machine Q h
    ∃ (o : A.Flag) (p : ∀ i, A.pin i ≠ o),
      (A.pins.withRoot o p).Prepared (∃ x, t.eval x) 18 := by
  intro Q A
  let G := skeleton Q (Scale.fourth h.1 h.sm)
  obtain ⟨P,c,b,r⟩ := G.layout h q (compatible Q (s^4)) (board_rational Q (q.pow 4))
  obtain ⟨o,p,l⟩ := unpinned Q h
  refine ⟨o,p,A.prepare b r o p (G.bounded h) ?_ ?_⟩
  · intro sat
    obtain ⟨f,y,z⟩ := l ((Reduction.equations_iff t).mp sat)
    exact ⟨f,(G.installed h f).mpr y,z⟩
  · intro f a
    exact (installed_real_iff t h).mp ⟨f,(G.installed h f).mp a⟩

end VertexDecision.Trace.Build
