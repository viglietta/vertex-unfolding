import VertexDecision.UniversalSupply
import VertexDecision.UniversalMouthPanel
import VertexDecision.UniversalMouthView
import VertexDecision.UniversalPortBarInside
import VertexDecision.UniversalClearFrameGraph

noncomputable section
namespace VertexDecision.Universal
open Trace Trace.Build
open VertexDecision.Array (Equation)
open Distance (Routed)
open VertexDecision.Universal.Lattice (rate)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {D : Design Q (rate u)} {M : Wire.Sheet u h Q → Motion}

theorem Distance.Routed.confined (r : Routed D M) (j : Lattice.Parts Q) : Mouth.Inside D M j := by
  cases d : j.1.val.dev with
  | check => exact Mouth.inside_check r j d
  | hinge => exact Mouth.inside_hinge r j d
  | bar => exact r.bar_inside j d

theorem Distance.Routed.complete (r : Routed D M) : (Wire.route u h Q).board.rigid M :=
  r.with_wires (fun i j => Mouth.local_clear r j (r.confined j) i)

namespace Wire

variable {V : Type} [Fintype V] [RealSystem.Enumeration V]

theorem exact_iff (t : ETR.Formula V) (h : 0 < u) (hu : 10^9 ≤ u)
    (size : ((Reduction.generate t).side:ℤ) ≤ u) :
    (∃ x, t.eval x) ↔ ∃ N, (route u h (Reduction.generate t).equations).board.rigid N := by
  constructor
  · intro sat
    obtain ⟨D,N,k⟩ := (Supply.formula t h hu size).mp sat
    exact ⟨N,k.complete⟩
  rintro ⟨N,k⟩
  exact extract t h hu k

theorem reference (t : ETR.Formula V) :
    let r := route _ (Distance.positive t) (Reduction.generate t).equations
    r.board.graph.Tree ∧
    (∀ i, (r.board.corners i).length ≤ 7) ∧
    ((∃ x, t.eval x) ↔ ∃ N, r.board.rigid N) := by
  have big : 10^9 ≤ Distance.denominator t := by unfold Distance.denominator; omega
  exact ⟨tree _ big _,width,exact_iff t _ big (by unfold Distance.denominator; omega)⟩

end Wire
end VertexDecision.Universal
