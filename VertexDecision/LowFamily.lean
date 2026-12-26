import VertexDecision.LowFrame

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Filter _root_.Topology

variable {U K R : Type} (A : Pins U K R)

structure UprightFamily (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (δ : ℝ → ℝ) (w : U → ℝ) : Prop where
  drawing : A.Drawing (X 0)
  chart : ∀ b, ContinuousAt (fun d => X d b) 0
  spatial : ∀ b, ContinuousAt (fun d => pos d b) 0
  varies : ContinuousAt δ 0
  limit : δ 0 = 0
  span : ∀ x, (A.site (X 0) x).1 ≠ (A.site (X 0) (A.along x)).1
  gap : ∀ x u, A.plates.uses u (A.point x) ∨ A.plates.uses u (A.point (A.along x)) →
    |(A.site (X 0) x).1 - (A.site (X 0) (A.along x)).1| < w u
  valid : ∀ᶠ d : ℝ in 𝓝[>] 0, A.Upright (X d) (pos d) (δ d) w
  exact : ∀ᶠ d : ℝ in 𝓝[>] 0, ScalarQ d → A.Exact (X d) (pos d) (δ d)

end VertexDecision.Cap.Pins
