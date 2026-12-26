import VertexDecision.DiskHigh26
import VertexDecision.DiskLow26
import VertexDecision.DiskTrimBuild

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Outline DiskSection
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R] (A : Pins U K R)
    (special : A.WallIndex) {r : A.Tile} (sel : Nonroot r → Fin 3)
    (order : Ordinary A.WallIndex sel → Bool) (chart : Chart A.WallIndex sel)

local notation "Disk" => UnitDisk A.WallIndex sel
local notation "Face" => TrimF U A.WallIndex sel
local notation "Pt" => TrimV (Low (R:=R)) A.WallIndex A.Bottom sel
local notation "uses" => A.strip.trimUses special sel order chart A.stripBase A.tile_count

variable (g : UnitDisk A.WallIndex sel → Fin 3) {G : Links A.Tile (Nonroot r)}
    {p : TrimV (Low (R:=R)) A.WallIndex A.Bottom sel → V3}
    {s : TrimF U A.WallIndex sel → V3 → Prop}
    {adj : TrimV (Low (R:=R)) A.WallIndex A.Bottom sel →
      TrimV (Low (R:=R)) A.WallIndex A.Bottom sel → Prop}

theorem trim_sharp (hit : A.strip.Hits G sel) (h : PolyhedralSphere s p (uses g) adj)
    (le : ∀ v, Flags.mass (adj v) ≤ 27) :
    ∃ v, Flags.mass (adj v) = 27 := by
  obtain ⟨d,i,bad⟩ := A.strip_high_sharp special sel order chart g hit
  refine ⟨.inl (socket sel d i),Nat.le_antisymm (le _) ?_⟩
  rw [neighbors h]
  exact Nat.lt_of_not_ge (fun low => bad (Few.mass.mpr low))

theorem trim_low (h : PolyhedralSphere s p (uses g) adj) (x : Low (R:=R)) :
    Flags.mass (adj (.inl (.inl (.inl x)))) ≤ 23 := by
  rw [neighbors h]
  apply Few.mass.mp
  apply Few.split (n:=23) (m:=0) (A.strip_core_low23 special sel order (standard sel) x)
  apply Few.none
  rintro ⟨d,f⟩ ⟨i|i,_,e⟩ <;> cases e

end
end VertexDecision.Cap.Pins
