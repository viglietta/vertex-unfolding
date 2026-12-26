import VertexDecision.PinSurface
import VertexDecision.Cell
import VertexDecision.Width
import Flare.Rational

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare

variable {U K R : Type} (A : Pins U K R)

def site (X : A.Bottom → V2) (x : R) := X (A.point x)

structure Drawing (X : A.Bottom → V2) : Prop where
  side : ∀ x y, A.owner x = A.owner y → y ≠ x → y ≠ A.along x →
    0 < Cell.turn (A.site X x) (A.site X (A.along x)) (A.site X y)
  separate : ∀ u v, u ≠ v → ∃ n : V2, ∃ c : ℝ,
    (∀ b, A.plates.uses u b → 0 ≤ dot2 n (X b) - c ∧
      (dot2 n (X b) = c → A.plates.uses v b)) ∧
    (∀ b, A.plates.uses v b → dot2 n (X b) - c ≤ 0 ∧
      (dot2 n (X b) = c → A.plates.uses u b))

def baseFace (pos : A.Bottom → V3) (u : U) := FaceOn pos A.plates.uses u

structure Upright (X : A.Bottom → V2) (pos : A.Bottom → V3) (δ : ℝ) (w : U → ℝ) :
    Prop extends A.Drawing X where
  positive : 0 < δ
  scale : ∀ b, (pos b).1 = (X b).1 ∧ (pos b).2.1 = δ * (X b).2
  flat : ∀ u, Separation.FlatFace {x | A.baseFace pos u x}
  width : ∀ u, 0 < w u ∧ Width3 (A.baseFace pos u) (w u)
  short : ∀ x u, A.plates.uses u (A.point x) ∨ A.plates.uses u (A.point (A.along x)) →
    sq2 (Separation.xy (pos (A.point x)) - Separation.xy (pos (A.point (A.along x)))) <
      (w u)^2

def Exact (X : A.Bottom → V2) (pos : A.Bottom → V3) (δ : ℝ) : Prop :=
  ScalarQ δ ∧ ∀ b, PointQ (pos b) ∧ ScalarQ (X b).1 ∧ ScalarQ (X b).2

end VertexDecision.Cap.Pins
