import VertexDecision.OrientedRim
import VertexDecision.OrientedMountPrinted
import VertexDecision.SweepClock
import VertexDecision.Bounded
import VertexDecision.InputFit

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Outline Patch DiskSection Parameters
open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} [Fintype R] [Fintype U] [Fintype K]

def CoreOrder (A : Pins U K R) {j : A.Tile} (sel : Nonroot j → Fin 3)
    (v : CoreV (Plates.Belt R) A.WallIndex A.Bottom sel → V3)
    (core : CoreF U A.WallIndex sel → Branches.FaceTriple) :=
  (∀ a, ∃ x y, A.owner x = a ∧ A.owner x = A.owner y ∧ y ≠ x ∧ y ≠ A.along x ∧
    core (.inl a) = ⟨v (.inr (A.point x)),v (.inr (A.point (A.along x))),v (.inr (A.point y))⟩) ∧
  (∀ i, let w := host A.plates.special i A.plates.special
        core (coreStart (splitEdge A.plates.special sel) (.inr i)) =
          ⟨v (.inr (A.foundation.floor w)),v (.inl (corner (A.plan.foot w))),
            v (.inl (corner (A.plan.foot (A.plan.succ w))))⟩)

def SignedRun (A : Pins U K R) (task : Prop) (n : ℕ) {j : A.Tile} (sel : Nonroot j → Fin 3)
    (G : Links A.Tile (Nonroot j)) (order : Ordinary A.WallIndex sel → Bool)
    (v : CoreV (Plates.Belt R) A.WallIndex A.Bottom sel → V3) (M t : ℝ) :=
  ∃ which L rank,
    A.plan.Parameters A.plates.special sel order A.foundation A.tile_count
      v tipIndex which G M (slots (UnitDisk A.WallIndex sel)) t L rationals rank ∧
    Prices n v M (slots (UnitDisk A.WallIndex sel)) t rank ∧
    (A.Original sel v ↔ task) ∧
    (A.Original sel v → ∀ core, A.CoreOrder sel v core →
      (∀ f, (core f).nondegenerate (A.plan.coreFace A.plates.special sel order A.foundation A.tile_count v f)) →
      SignedStarting (splitEdge A.plates.special sel)
      (A.plan.coreFace A.plates.special sel order A.foundation A.tile_count v)
      (A.plan.pin A.plates.special sel order v tipIndex which) t M core) ∧
    SortedBy M (rimPos sel v) rank

end VertexDecision.Cap.Pins
