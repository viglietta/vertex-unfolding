import VertexDecision.DiskShortReal
import VertexDecision.DiskShortDegree
import VertexDecision.DiskShortGlobalSchedule

noncomputable section
namespace VertexDecision.Cap.Pins.StripCore
open Flare Outline DiskSection
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    (c : A.StripCore)

local notation "Disk" => UnitDisk A.WallIndex c.sel
local notation "Cut" => splitEdge A.sideLabel c.sel
local notation "Wall" => A.strip.coreFace A.sideLabel c.sel c.order A.stripBase A.tile_count c.p
local notation "Pt" => ShortV (Low (R:=R)) A.WallIndex A.Bottom c.sel
local notation "Face" => ShortF U A.WallIndex c.sel


local notation "Uses" => A.strip.shortUses A.sideLabel c.sel c.order
local notation "Edge" => A.strip.shortEdge A.sideLabel c.sel c.order

variable {c} {b : Batch (UnitDisk A.WallIndex c.sel)}
    {g : UnitDisk A.WallIndex c.sel → Fin 3} {W : UnitDisk A.WallIndex c.sel → V3}

local notation "Body" => shortened c.sel c.p b g W
local notation "FlagsAt" => Uses b.sort A.stripBase A.tile_count g
local notation "Adj" => Edge b.sort A.stripBase A.tile_count g

theorem short_cleared (h : ShortBand.Global c.M c.q Wall (rimPos c.sel c.p) c.rank b g W)
    (defined : ∀ d, (b.chart d).Defined rationals) (exact : ∀ d, b.t d ∈ rationals) :
    ∃ (x : Pt → ETR.Point) (a : ℕ), 0 < a ∧
      ETR.spatial ∘ x = Dilation.mul (a:ℝ) Body ∧
      PolyhedralSphere (FaceOn (ETR.spatial ∘ x) FlagsAt) (ETR.spatial ∘ x) FlagsAt Adj := by
  obtain ⟨y,eq⟩ := rational_input _ (short_rational h defined exact)
  have hp := Dilation.positive y
  have real : 0 < (Dilation.common y : ℝ) := by exact_mod_cast hp
  refine ⟨Dilation.integer y (Dilation.common y),Dilation.common y,hp,?_⟩
  rw [Dilation.cleared,eq]
  exact ⟨rfl,Dilation.sphere real (short_realized h)⟩


end
end VertexDecision.Cap.Pins.StripCore
