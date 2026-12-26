import VertexDecision.UniversalKit

noncomputable section
namespace VertexDecision.Universal
open Flare Trace Trace.Build Relation

def Block.filled {I : Type} (B : Block I) :=
  ∀ P : I → Prop, (∀ i ∈ B.first, P i) → (∀ i ∈ B.last, P i) →
    (∀ k ∈ B.data.pins, P k.src → P k.dst) → ∀ i, P i

namespace SocketBlock
open Bar Bar.Node Piece
variable {s : ℤ} {k : ℝ}

theorem filled (r : Mark s k) (p : XY) : (packageFor r p).filled := by
  intro P a b link
  have rackP (up : Bool) (n : Bar.Node) : P (rack up n) := by
    refine upward (P:=fun i => P (rack up i)) ?_ ?_ n
    · cases up
      · exact a _ (.head _)
      exact b _ (.head _)
    exact fun i e => link _ (list_seam r p up i e)
  have pin := link (base r p) (.head _) (rackP false (arm true 17))
  rintro (⟨up,n⟩|_|_)
  · exact rackP up n
  · exact pin
  exact link (tip r) (.tail _ (.head _)) pin

end SocketBlock

namespace Lattice
open VertexDecision.Array (Equation)

theorem filled (u : ℤ) (h : 0 < u) (z : Slot) (i : Fin 8) (v : Device) :
    (station u h z i v).filled := by
  cases v with
  | check t =>
    intro P a b _ j
    change Bool at j
    cases j
    · exact a _ (.head _)
    exact b _ (.head _)
  | bar long => exact SocketBlock.filled _ _
  | hinge =>
    let q := firstTip u z
    change (Member.block u q).filled
    intro P a b f j
    have w : P .first := f ⟨.top,.first,q,0⟩ (.head _) (a _ (.head _))
    cases j with
    | top => exact a _ (.head _)
    | low => exact b _ (.head _)
    | upperKey => exact a _ (.tail _ (.head _))
    | lowerKey => exact b _ (.tail _ (.head _))
    | first => exact w
    | last => exact f ⟨.first,.last,Member.diag u,0⟩ (.tail _ (.head _)) w

end Lattice
end VertexDecision.Universal
