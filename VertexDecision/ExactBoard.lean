import VertexDecision.ExactFaces
import VertexDecision.Compatible
import VertexDecision.Occupancy

noncomputable section
namespace VertexDecision.Trace.Build
open Flare VertexDecision.Array
open scoped Classical

theorem test_rational (t : Test) {k : ℝ} (h : ScalarQ k) :
    ScalarQ (t.rise k) ∧ ScalarQ t.skew := by
  cases t <;> simp only [Test.rise,Test.skew] <;> constructor <;> scalar_closure

theorem head_rational {h m : ℝ} (a : ScalarQ h) (b : ScalarQ m) {r : RodKind}
    {l : Bool} (long : Bool) (i : Head r l) : (Head.desc h m long i).exact := by
  cases r <;> simp only [Head.desc,Head.profile] <;> split_ifs
  all_goals first | trivial | exact ⟨ScalarQ.zero,b⟩

theorem board_rational {n m : ℕ} (Q : Fin m → Equation (Fin n))
    {k : ℝ} (a : ScalarQ k) (u : Main Q) : (describe Q k u).exact := by
  rcases u with g|⟨p,i|i⟩
  · trivial
  · trivial
  · obtain ⟨t,b⟩ := test_rational p.dev.test a
    exact head_rational t b _ i

end VertexDecision.Trace.Build
