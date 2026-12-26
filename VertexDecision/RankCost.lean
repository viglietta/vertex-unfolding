import VertexDecision.SpacingLimit
import VertexDecision.RatCost

noncomputable section
namespace VertexDecision.DiskSection

open Flare

variable {D : Type} [Fintype D]
theorem slots_cost (D : Type) [Fintype D] : SmallRat (Nat.card D+1) (slots D) := by
  rw [Nat.card_eq_fintype_card]
  exact (SmallRat.count _).add (SmallRat.one 0)

theorem rank_cost (u : D → Fin 3 → V3) (d : D) : SmallRat (Nat.card D+1) (rank u d) := by
  rw [Nat.card_eq_fintype_card]
  exact ((SmallRat.count _).mono (Finset.card_le_univ (predecessors u d))).add (SmallRat.one 0)

theorem numbering_cost (θ : ℝ) (u : D → Fin 3 → V3) (d : D) :
    SmallRat (Nat.card D+1) (numbering θ u d) := rank_cost _ _

end VertexDecision.DiskSection
