import VertexDecision.DiskShortEulerCount
import VertexDecision.ShortDegree

noncomputable section
namespace VertexDecision.Cap.Outline
open DiskSection Flare
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000

variable {V T P B U : Type} {r : T}
    (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
    (order : Ordinary P sel → Bool) (chart : Chart P sel)
    [Fintype P] [Fintype T]
    (C : Walls.Base L.perm B U) (count : Fintype.card T + 2 = Fintype.card (Option P))
    (g : UnitDisk P sel → Fin 3)
    [Fintype V] [Fintype B] [Fintype U]

local notation "Use" => L.shellUses special sel order chart C count
local notation "Adj" => L.shellEdge special sel order chart C count
local notation "Use22" => L.shortUses special sel order chart C count g
local notation "Pt" => ShortV V P B sel
local notation "Face" => ShortF U P sel
local notation "OldPt" => SurfaceV V P B sel
local notation "OldFace" => IndexF U P sel

theorem short_euler_transfer
    (old : 2 * (Fintype.card OldPt + Fintype.card OldFace) = Flags.size Use + 4) :
    2 * (Fintype.card Pt + Fintype.card Face) = Flags.size Use22 + 4 := by
  rw [← short_vertices_delta,← short_faces_delta,
    ← L.short_flags_delta special sel order chart C count g] at old
  omega

theorem short_flag_euler {p : OldPt → V3} {s : OldFace → V3 → Prop}
    (old : PolyhedralSphere s p Use Adj) :
    2 * (Fintype.card Pt + Fintype.card Face) = Flags.size Use22 + 4 := by
  apply L.short_euler_transfer special sel order chart C count g
  rw [old.euler,Flags.darts Use Adj old.closed old.twoSides]

theorem short_euler {p : OldPt → V3} {s : OldFace → V3 → Prop}
    (old : PolyhedralSphere s p Use Adj) {adj : Pt → Pt → Prop}
    (closed : ∀ x y, adj x y → ExactlyTwo (fun f => Use22 f x ∧ Use22 f y))
    (twoSides : ∀ x f, Use22 f x → ExactlyTwo (fun y => adj x y ∧ Use22 f y)) :
    2 * (Fintype.card Pt + Fintype.card Face) =
      Fintype.card {z : Pt × Pt // adj z.1 z.2} + 4 := by
  rw [Flags.darts Use22 adj closed twoSides]
  exact L.short_flag_euler special sel order chart C count g old

theorem short_combinatorial
    (sides : ∀ u, Circuit (C.plate u) (Walls.sole C))
    (allLow : Function.Surjective (L.base ∘ L.wall))
    (plate : Flags.size C.plate + 1 = Fintype.card B + Fintype.card U)
    (bottom : Flags.size (Walls.feet L.perm C.floor) =
      Fintype.card (Option P) + Flags.size C.plate) :
    2 * (Fintype.card Pt + Fintype.card Face) = Flags.size Use22 + 4 := by
  apply L.short_euler_transfer special sel order chart C count g
  have two := fun x f => (L.face_cycle special sel order chart C count sides f).two x
  rw [← Flags.darts Use Adj (L.shell_closed special sel order chart C count) two]
  exact L.euler special sel order chart C count allLow plate bottom two

end VertexDecision.Cap.Outline

namespace VertexDecision.Cap.Pins
section
attribute [-instance] Fintype.decidableMemRangeFintype
open Flare Outline
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R] (A : Pins U K R)
    (special : A.WallIndex) {r : A.Tile} (sel : Nonroot r → Fin 3)
    (order : Ordinary A.WallIndex sel → Bool) (chart : Chart A.WallIndex sel)
    (g : UnitDisk A.WallIndex sel → Fin 3)

local notation "Use22" => A.strip.shortUses special sel order chart A.stripBase A.tile_count g
local notation "Face" => ShortF U A.WallIndex sel
local notation "Pt" => ShortV (Low (R:=R)) A.WallIndex A.Bottom sel

private theorem transfer {X Y : Type} {i j : Fintype X} {k l : Fintype Y}
    {p : Y → X → Prop}
    (h : 2 * (@Fintype.card X i + @Fintype.card Y k) = @Flags.size Y X k i p + 4) :
    2 * (@Fintype.card X j + @Fintype.card Y l) = @Flags.size Y X l j p + 4 := by
  rwa [Subsingleton.elim j i,Subsingleton.elim l k]

theorem short_flag_euler :
    2 * (Fintype.card Pt + Fintype.card Face) = Flags.size Use22 + 4 := by
  have k := A.plates.plate_flags
  have bottom := (A.plates.feet_count A.strip A.strip_order).trans
    (congrArg (Nat.add (Fintype.card (Option A.WallIndex))) k.symm)
  have total := (congrArg (fun m => m + 1) k).trans A.bottom_count.symm
  exact transfer (A.strip.short_combinatorial special sel order chart A.stripBase A.tile_count g
    (A.plates.base_circuit A.strip A.strip_order) A.strip_complete total bottom)

theorem short_euler {adj : Pt → Pt → Prop}
    (closed : ∀ x y, adj x y → ExactlyTwo (fun f => Use22 f x ∧ Use22 f y))
    (twoSides : ∀ x f, Use22 f x → ExactlyTwo (fun y => adj x y ∧ Use22 f y)) :
    2 * (Fintype.card Pt + Fintype.card Face) =
      Fintype.card {z : Pt × Pt // adj z.1 z.2} + 4 := by
  rw [Flags.darts Use22 adj closed twoSides]
  exact A.short_flag_euler special sel order chart g

end
end VertexDecision.Cap.Pins
