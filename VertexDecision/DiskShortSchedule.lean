import VertexDecision.DiskShortGlobalSchedule
import VertexDecision.DiskShortGeometry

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


theorem short_rational_schedule :
    ∃ b : Batch Disk, c.Scheduled c.allowance b ∧
      (∀ d, (b.chart d).Defined rationals) ∧ (∀ d, b.t d ∈ rationals) ∧ ∀ d, c.t ≤ b.t d := by
  obtain ⟨s,e⟩ := A.strip.allocate A.sideLabel c.sel c.order c.p Parameters.tipIndex c.which
    c.G c.ready.hits
  obtain ⟨pilot,_⟩ := c.ready.construct
  let m := s.dock (exact_tree _ _ _ _ c.ready.spans) Cut pilot
  obtain ⟨height,drop,positive,exact,far⟩ := m.make_heights c.M c.allowance c.t
    (Fintype.card (A.FinalFaces c.sel)+1)
    c.ready.space.big c.ready.scale (Nat.succ_pos _)
  obtain ⟨σ,k,h⟩ := c.ready.space.field c.ready.core.frame c.ready.scale c.ready.many
    c.ready.ranks (fun _ _ => c.ready.positions _)
  let H := fun i => 1000*c.M*height i
  have high (i) : height i < H i := by
    unfold H
    exact lt_mul_of_one_lt_left (positive i) (by linarith only [c.ready.space.big])
  have possible (i) := (k i).grid_avoids (positive i) (high i)
    (by linarith only [(h i).1.valid.many] : 0 < c.q)
  choose j ok using possible
  let b : Batch Disk := ⟨σ,k,height,fun i => (k i).candidate c.q (H i) (j i)⟩
  have valid : b.Valid c.M c.q Wall (rimPos c.sel c.p) c.rank :=
    ⟨c.ready.space,fun i => (h i).1,positive,fun i => ⟨H i,high i,j i,rfl,ok i⟩⟩
  exact ⟨b,⟨⟨valid,rfl,fun i => ⟨j i,rfl⟩⟩,s,⟨drop.large,drop.drop⟩,e⟩,fun i => (h i).2,exact,far⟩

end
end VertexDecision.Cap.Pins.StripCore
