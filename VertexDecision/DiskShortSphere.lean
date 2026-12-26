import VertexDecision.DiskShortGeometry
import VertexDecision.DiskShortLink
import VertexDecision.DiskShortCycleShell
import VertexDecision.DiskShortClosedReach
import VertexDecision.DiskShortEuler

noncomputable section
namespace VertexDecision.Cap.Outline
open DiskSection Flare Flare.Sections
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 450000

variable {V T P B U : Type} {r : T} {L : Outline V T P} {special : P}
    (sel : Nonroot r → Fin 3) {order : Ordinary P sel → Bool}
    [Fintype P] [Fintype T] {C : Walls.Base L.perm B U}
    {count : Fintype.card T + 2 = Fintype.card (Option P)}

local notation "D" => UnitDisk P sel

variable {sel}
variable {p : CoreV V P B sel → V3} {b : Batch (UnitDisk P sel)} {g : UnitDisk P sel → Fin 3} {W : UnitDisk P sel → V3}
    {M q : ℝ} {rank : UnitDisk P sel → ℝ}

local notation "WallsAt" => L.coreFace special sel order C count p
local notation "At" => shortened sel p b g W
local notation "U26" => L.shortUses special sel order b.sort C count g

local notation "E26" => L.shortEdge special sel order b.sort C count g

variable (core : L.CoreGeometry special sel order C count p)
variable (h : ShortBand.Global M q (L.coreFace special sel order C count p) (rimPos sel p) rank b g W)
include core h

omit h in
theorem short_covered (sort : Chart P sel) (g : UnitDisk P sel → Fin 3) (v : ShortV V P B sel) :
    ∃ f, L.shortUses special sel order sort C count g f v := by
  rcases v with v|⟨d,_|i⟩
  · obtain ⟨f,a⟩ := core.covered v
    exact ⟨.inl f,a⟩
  · exact ⟨.inr (d,ShortBand.cap 0),.inr none,rfl,rfl⟩
  exact ⟨.inr (d,ShortBand.side i),.inr (some i),.inl rfl,rfl⟩

variable [Fintype V] [Fintype B] [Fintype U]

theorem short_sphere
    (sides : ∀ u, Circuit (C.plate u) (Walls.sole C))
    (low : Function.Surjective (L.base ∘ L.wall))
    (floor : Function.Surjective C.floor)
    (euler : 2*(Fintype.card (ShortV V P B sel)+Fintype.card (ShortF U P sel)) = Flags.size U26 + 4) :
    PolyhedralSphere (FaceOn At U26) At U26 E26 := by
  have two := L.short_twoSides special sel order b.sort C count g sides
  have path := L.short_boundary special sel order b.sort C count g sides
  have shared := L.short_shared special sel order b.sort C count g
  have closed := L.short_closed special sel order b.sort C count g
  have joined := L.short_connected special sel order b.sort C count g low floor
  have inc : Topology.Incidence U26 E26 := {
    simple := L.short_simple special sel order b.sort C count g
    both := L.short_both special sel order b.sort C count g
    twoSides := two
    boundary := path
    shared := fun f j x y a b c d e l => (shared f j x y a b c d e l).1
    closed := closed
    links := L.short_links special sel order b.sort C count g
  }
  refine ⟨short_distinct core h,rfl,short_planar h core,
    fun f => (L.short_circuit special sel order b.sort C count g sides f).occupied,
    short_covered core b.sort g,inc.simple,inc.both,two,path,short_convex core h,
    short_proper core h,shared,short_nonflat core h,closed,inc.links,joined,?_,?_,
    inc.threeConnected joined⟩
  · rw [Flags.darts U26 E26 closed two]
    exact euler
  let d : D := along (first special)
  let f : ShortBand.Index → ShortV V P B sel := fun i => .inr (d,some i)
  have inj : Function.Injective f := fun _ _ e => Option.some.inj (Prod.mk.inj (Sum.inr.inj e)).2
  exact le_trans (by simp [ShortBand.Index] : 4 ≤ Fintype.card ShortBand.Index) (Fintype.card_le_of_injective f inj)

end VertexDecision.Cap.Outline
