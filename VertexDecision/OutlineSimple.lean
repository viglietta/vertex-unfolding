import VertexDecision.LowStability

noncomputable section
namespace VertexDecision.Cap
open Flare Plane Cell

namespace Outline

variable {V T P : Type} (L : Outline V T P)

structure Simple : Prop where
  direct : ∀ s j, L.base s = L.base j → L.base (turn s) = L.base (turn j) → s = j
  opposite : ∀ s j, L.base s = L.base (turn j) → L.base (turn s) = L.base j → L.mate s = j

theorem direct_simple (direct : ∀ s j, L.base s = L.base j → L.base (turn s) = L.base (turn j) → s = j)
    (long : ∀ w, L.succ (L.succ w) ≠ w) : L.Simple := by
  refine ⟨direct,?_⟩
  intro s j e g
  have flip (u : Side T) (ne : L.mate u ≠ u) : L.base (turn (L.mate u)) = L.base u :=
    (L.ends _ (L.mate_free ne)).symm.trans (congrArg L.base (L.reverse u))
  by_cases m : L.mate s = s
  · by_cases n : L.mate j = j
    · obtain ⟨x,rfl⟩ := (L.fixed _).mp m
      obtain ⟨y,rfl⟩ := (L.fixed _).mp n
      rw [L.follow] at e g
      exact (long x ((congrArg L.succ (L.unique g)).trans (L.unique e.symm))).elim
    · have u := direct s (L.mate j) (e.trans (L.ends _ n).symm) (g.trans (flip _ n).symm)
      rw [u,L.reverse]
  exact direct _ _ ((L.ends _ m).trans g) ((flip _ m).trans e)

end Outline
end VertexDecision.Cap
