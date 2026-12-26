import VertexDecision.DiskShortGlobalProper
import VertexDecision.DiskBudget

noncomputable section
namespace VertexDecision.Cap.Pins.StripCore
open Flare Outline DiskSection
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 470000

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    {c : A.StripCore}

local notation "Disk" => UnitDisk A.WallIndex c.sel
local notation "Wall" => A.strip.coreFace A.sideLabel c.sel c.order A.stripBase A.tile_count c.p

private theorem core_size {U E D : Type} {u : Fintype U} {e : Fintype E}
    {M δ : ℝ} {walls : Shell.Core U E → V3 → Prop} {rim : D → Fin 3 → V3} {s : E}
    (a : @Shell.Clear U E D u e M δ walls rim s) :
    0 < δ ∧ (∀ f x y, walls f x → walls f y → sq3 (x-y) ≤ δ^2) :=
  ⟨a.positive,a.small⟩

theorem Scheduled.short_global {b : Batch (UnitDisk A.WallIndex c.sel)}
    (h : c.Scheduled c.allowance b) (g : Disk → Fin 3) :
    ∃ W, ShortBand.Global c.M c.q Wall (rimPos c.sel c.p) c.rank b g W :=
  ShortBand.build h.1.1 c.ready.core.frame (core_size c.ready.clear).1 (core_size c.ready.clear).2 h.room g

end
end VertexDecision.Cap.Pins.StripCore
