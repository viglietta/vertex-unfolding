import VertexDecision.CornerBlocks
import VertexDecision.SurfaceCycles

noncomputable section
namespace VertexDecision.Cap.Pins
open Outline Flare
open scoped Classical

set_option synthInstance.maxSize 16384

variable {U K R : Type} (A : Pins U K R)

theorem visible : Function.Surjective A.plates.point := A.point_onto

abbrev Low := Plates.Belt R
abbrev WallIndex := A.plates.Label
abbrev Tile := (A.plates.subdivision A.visible).Chip

variable [Fintype R]

def plan : Outline (Low (R := R)) A.Tile A.WallIndex := A.plates.layout A.visible

theorem ordered (w : Option A.WallIndex) : A.plan.succ w = A.plates.walk w := rfl

theorem complete : Function.Surjective (A.plan.base ∘ A.plan.wall) := by
  change Function.Surjective ((A.plates.layout A.visible).base ∘
    (A.plates.layout A.visible).wall)
  rw [A.plates.layout_boundary]
  exact A.plates.mark.surjective

def foundation : Walls.Base A.plan.perm A.Bottom U :=
  A.plates.bands A.plan A.ordered

theorem private_end :
    A.plan.PrivateAnchor A.plates.special A.foundation (A.owner A.root) :=
  A.plates.anchor A.plan A.ordered

variable [Fintype K] [Fintype U]

theorem tile_count : Fintype.card A.Tile + 2 = Fintype.card (Option A.WallIndex) :=
  A.plates.count A.visible A.bottom_count

theorem exposed_count : Fintype.card A.Tile + 2 = Fintype.card R * 4 :=
  A.tile_count.trans A.plates.wall_count

theorem at_least : 2 ≤ Fintype.card A.Tile := by
  have pos : 0 < Fintype.card R := Fintype.card_pos_iff.mpr ⟨A.root⟩
  have := A.exposed_count
  omega

def baseTile := Classical.choice (Fintype.card_pos_iff.mp
  (Nat.lt_of_lt_of_le (by decide : 0 < 2) A.at_least))

theorem generated {r : A.Tile} (sel : Nonroot r → Fin 3)
    (order : Ordinary A.WallIndex sel → Bool) (chart : Chart A.WallIndex sel)
    {p : SurfaceV (Low (R := R)) A.WallIndex A.Bottom sel → V3}
    (h : A.plan.Installed A.plates.special sel order A.foundation A.tile_count chart p) :
    let C := A.foundation
    let s := A.plates.special
    PolyhedralSphere (A.plan.shellFace s sel order chart C A.tile_count p) p
      (A.plan.shellUses s sel order chart C A.tile_count)
      (A.plan.shellEdge s sel order chart C A.tile_count) := by
  have a := A.sphere A.plan A.ordered sel order chart A.tile_count A.complete h
  exact sphereFintype a

end VertexDecision.Cap.Pins
