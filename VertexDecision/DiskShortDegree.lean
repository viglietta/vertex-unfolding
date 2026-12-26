import VertexDecision.DiskShortPlan
import VertexDecision.DiskShortShell
import VertexDecision.DiskLow26
import VertexDecision.DiskCore

noncomputable section
namespace VertexDecision.Cap.Outline
open DiskSection
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
set_option Elab.async false

variable {V T P : Type} (L : Outline V T P) (special : P)
    (sel : Nonroot L.root → Fin 3) (order : Ordinary P sel → Bool)
    (chart : Chart P sel)


variable [Fintype P] [Fintype T] {B U : Type}
    (C : Walls.Base L.perm B U) (count : Fintype.card T + 2 = Fintype.card (Option P))
    {G : Links T (Nonroot L.root)}

local notation "Use" => L.shortUses special sel order chart C count (L.scheme sel chart)

theorem short_high (hit : L.Hits G sel) (i : Fin 3) (d : UnitDisk P sel) :
    Few (fun f => Use f (.inl (socket sel d i))) 25 := by
  have a := L.short_rim special sel order chart C count (L.scheme sel chart) d i
  rcases L.core_high special sel order (standard sel) C count i d with ⟨⟨p,h⟩,q⟩|q
  · have ne : L.scheme sel chart d ≠ (chart d).symm i := by
      have e : ((L.wall (some p)).1,along (interior (L.wall (some p)).2)) =
          ((i,d) : Address P sel) := Sum.inr.inj h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact (chart _).symm.injective.ne (L.favored_nonwall sel p hit)
    exact Few.split (n:=17) (m:=8) q (a.weaken (Nat.add_le_add_right (side_room _ _ ne) 2))
  exact Few.split (n:=14) (m:=11) q (a.weaken
    ((Nat.add_le_add_right (any_room _ _) 2).trans (by decide)))

end VertexDecision.Cap.Outline

namespace VertexDecision.Cap.Pins
open Flare Outline DiskSection
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R] (A : Pins U K R)
    (special : A.WallIndex) (sel : Nonroot A.strip.root → Fin 3)
    (order : Ordinary A.WallIndex sel → Bool) (chart : Chart A.WallIndex sel)
    {G : Links A.Tile (Nonroot A.strip.root)}

local notation "Pt" => ShortV (Low (R:=R)) A.WallIndex A.Bottom sel
local notation "uses" => A.strip.shortUses special sel order chart A.stripBase A.tile_count
  (A.strip.scheme sel chart)

theorem short_incident (hit : A.strip.Hits G sel)
    (v : Pt) : Few (fun f => uses f v) 25 := by
  rcases v with ((x|⟨i,d⟩)|b)|⟨d,i⟩
  · exact A.strip.short_old special sel order chart A.stripBase A.tile_count _
      (.inl (.inl x)) (by intro d i k; cases k)
      ((A.strip_core_low23 special sel order (standard sel) x).weaken (by decide))
  · exact A.strip.short_high special sel order chart A.stripBase A.tile_count hit i d
  · exact A.strip.short_old special sel order chart A.stripBase A.tile_count _
      (.inr b) (by intro d i k; cases k)
      ((A.strip_core_bottom special sel order (standard sel) b).weaken (by decide))
  exact (A.strip.short_inner special sel order chart A.stripBase A.tile_count _
    d i).weaken (by decide)

theorem at_most_twenty_five (hit : A.strip.Hits G sel) (v : Pt) :
    Flags.mass (fun f => uses f v) ≤ 25 :=
  Few.mass.mp (A.short_incident special sel order chart hit v)

end
end VertexDecision.Cap.Pins
