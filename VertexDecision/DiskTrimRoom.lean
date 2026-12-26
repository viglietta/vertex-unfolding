import VertexDecision.DiskTrimBuild
import VertexDecision.DiskTrimMetricClear

noncomputable section
namespace VertexDecision.DiskSection.Trim
open Flare
variable {F D : Type} {M q : ℝ} {walls : F → V3 → Prop} {rim : D → Fin 3 → V3}
    {rank : D → ℝ} {b : Batch D} {g : D → Fin 3} {W : D → V3}

def Room (b : Batch D) (g : D → Fin 3) (W : D → V3) : Prop :=
  ∀ d o z, ∃ (s : Profile.Path (profile b g d) (b.t d) (W d) o z)
    (f : Fin 13 × Bool → V2), (∀ i, s.Safe i (f i)) ∧
      ∀ i j, i ≠ j → Disjoint (DiskStrict.square (b.t d) (f i)) (DiskStrict.square (b.t d) (f j))

theorem Global.room (h : Global M q walls rim rank b g W) : Room b g W := by
  intro d o z
  obtain ⟨s⟩ := (h.works d).paths o z
  exact ⟨s,s.clearance (h.close d) (h.valid.ready d).valid (h.valid.positive d)⟩

end VertexDecision.DiskSection.Trim
