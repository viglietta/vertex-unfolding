import VertexDecision.DiskShortMapLinks
import VertexDecision.DiskShortMetricPath

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile
open Flare

def pos (c : Profile) (t : ℝ) (W : V3) : Pt → V3
  | .inl i => c.anchor i
  | .inr none => W
  | .inr (some i) => c.point t i

variable (c : Profile) (t : ℝ) (W : V3)

theorem position (k : Pt) :
    c.pos t W k = c.C.pos t W (Sum.map id (Option.map c.idx) k) := by
  rcases k with k|(_|k) <;> rfl

end VertexDecision.DiskSection.ShortBand.Profile
