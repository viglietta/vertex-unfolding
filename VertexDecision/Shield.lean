import VertexDecision.Assembly
import VertexDecision.Metric

noncomputable section
namespace VertexDecision
open Flare Cap

variable {C D S E : Type} {face : Face C D S → V3 → Prop}
variable [Fintype C] [Fintype D] (P : Parts face)

structure Shield (P : Parts face) where
  diameter : ℝ
  angle : ℝ
  pos : 0 < diameter
  theta : 0 < angle
  small : angle ≤ 1/10
  core : ∀ c p q, face (.inl c) p → face (.inl c) q → sq3 (p-q) ≤ diameter^2
  distinct : ∀ d e s t p, face (.inr (d,s)) p → face (.inr (e,t)) p → d = e
  ends : ∀ c d s p, face (.inl c) p → face (.inr (d,s)) p →
    ∃ u v L, face (.inr (d,s)) u ∧ face (.inr (d,s)) v ∧
      0 < L ∧ 200 * (2 * Fintype.card C * diameter) ≤ angle * L ∧ Arms angle L (u-p) (v-p)
  narrow : ∀ a ∈ P.ordinary, ∀ b, P.plate b → ∀ z, face (.inl a) z → face (.inl b) z →
    ∃ w : ℝ, 0 ≤ w ∧ Width3 (face (.inl b)) (w+3*angle*(2 * Fintype.card C * diameter)) ∧
      ∀ d e, d ≠ e → ∀ s t p q,
        face (.inl a) p → face (.inr (d,s)) p → face (.inl a) q → face (.inr (e,t)) q →
          sq3 (p-q) ≤ w^2

namespace Shield
variable {P} (M : Shield P)

theorem big : 0 < 2 * (Fintype.card C : ℝ) * M.diameter := by
  have : Nonempty C := ⟨P.root⟩
  have := M.pos
  have := Fintype.card_pos (α := C)
  positivity

def bounds : Bounds face where
  diameter := M.diameter
  radius := 2 * Fintype.card C * M.diameter
  pos := M.pos
  big := le_rfl
  radius_pos := M.big
  small := M.core
  separate := M.distinct
  spread := by
    intro c d s p a b
    obtain ⟨u,v,L,i,j,l,k,m⟩ := M.ends c d s p a b
    exact ⟨u,v,i,j,(m.metrics M.big M.theta M.small l k).2⟩

theorem widths : P.WidthData M.bounds M.angle := by
  refine ⟨M.theta,M.small,?_,M.narrow⟩
  intro a _ d s p x y
  obtain ⟨u,v,L,i,j,l,k,m⟩ := M.ends a d s p x y
  refine ⟨u,v,i,j,?_⟩
  have h := (m.metrics M.big M.theta M.small l k).1
  rw [sub_sub_sub_cancel_right] at h
  exact h

end Shield

end VertexDecision
