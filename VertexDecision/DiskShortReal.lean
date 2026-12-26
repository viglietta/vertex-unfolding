import VertexDecision.DiskShortSchedule
import VertexDecision.DiskShortSphere

noncomputable section
namespace VertexDecision.Cap.Pins.StripCore
open Flare Outline DiskSection
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 310000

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

theorem short_rational
    (h : ShortBand.Global c.M c.q Wall (rimPos c.sel c.p) c.rank b g W)
    (defined : ∀ d, (b.chart d).Defined rationals) (exact : ∀ d, b.t d ∈ rationals)
    (v : Pt) : Over rationals (shortened c.sel c.p b g W v) := by
  rcases v with v|⟨d,_|i⟩
  · exact c.ready.positions v
  · change Over rationals (W d)
    obtain ⟨j,hj⟩ := h.tip d
    rw [hj]
    exact (defined d).tip c.ready.many
      (rationals.mul_mem (rationals.mul_mem (by exact_mod_cast natCast_mem rationals 1000)
        c.ready.scale) (exact d)) j
  exact (defined d).point (exact d) (ShortBand.keep (g d) i)

private theorem transfer {X Y : Type} {i j : Fintype X} {k l : Fintype Y}
    {p : Y → X → Prop}
    (h : 2 * (@Fintype.card X i + @Fintype.card Y k) = @Flags.size Y X k i p + 4) :
    2 * (@Fintype.card X j + @Fintype.card Y l) = @Flags.size Y X l j p + 4 := by
  rwa [Subsingleton.elim j i,Subsingleton.elim l k]

theorem short_realized
    (h : ShortBand.Global c.M c.q Wall (rimPos c.sel c.p) c.rank b g W) :
    let p := shortened c.sel c.p b g W
    let u := Uses b.sort A.stripBase A.tile_count g
    PolyhedralSphere (FaceOn p u) p u (Edge b.sort A.stripBase A.tile_count g) := by
  exact sphereFintype (short_sphere c.ready.core h (A.plates.base_circuit A.strip A.strip_order)
    A.strip_complete (A.plates.floor_onto A.strip A.strip_order A.point_onto)
    (transfer (A.short_flag_euler A.sideLabel c.sel c.order b.sort g)))

end
end VertexDecision.Cap.Pins.StripCore
