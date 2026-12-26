import VertexDecision.StripBuildReplay
import VertexDecision.ShortDegreeLift
import VertexDecision.SimultaneousStage

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Plane Plates Outline

variable {U K R : Type} {A : Pins U K R} {Y : Belt R → V2}

theorem StrictBlocks.strip_turn [Fintype R] (h : A.StrictBlocks Y) :
    A.strip.Oriented Y := strip_oriented h

theorem strip_low [Fintype R] {Y : Belt R → V2}
    (g : A.grid.CleanPlan Y) : A.strip.LowMesh Y := strip_mesh g

variable (A : Pins U K R) [Fintype R]

abbrev strip_outline := A.strip

theorem strip_onto : Function.Surjective (A.strip.base ∘ A.strip.wall) := A.strip_complete

theorem strip_floor (w : Option A.WallIndex) :
    A.strip.base (A.strip.wall w) = A.plates.mark w :=
  congrFun (A.plates.strip_boundary A.visible) w

section
open scoped Classical
set_option synthInstance.maxSize 16384
theorem strip_legacy {U K R : Type} [Fintype U] [Fintype K] [Fintype R]
    (A : Pins U K R) {r : A.Tile} (sel : Nonroot r → Fin 3)
    (order : Ordinary A.WallIndex sel → Bool) (chart : Chart A.WallIndex sel)
    (_ : ∀ u, Flags.mass (A.plates.uses u) ≤ 18)
    (v : SurfaceV (Low (R:=R)) A.WallIndex A.Bottom sel) :
    Few (fun f => A.strip.shellUses A.plates.special sel order chart A.stripBase A.tile_count f v) 164 :=
  (A.strip_incident A.plates.special sel order chart v).weaken (by decide)

end
end VertexDecision.Cap.Pins

namespace VertexDecision.StripBuild
open Lean Cap.Pins

def initial : List (Name × Name) := [
    (``incident_bound,``strip_legacy),
    (``plan,``strip_outline),
    (``complete,``strip_onto),
    (``plan_start,``strip_floor),
    (``mesh_low,``strip_low),
    (``simple_tiles,``strip_simple),
    (``StrictBlocks.oriented,``StrictBlocks.strip_turn)]

end VertexDecision.StripBuild
