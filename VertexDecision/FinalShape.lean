import VertexDecision.TreeCost
import VertexDecision.VertexDegree
import VertexDecision.WallStart

noncomputable section
namespace VertexDecision
open Flare Cap Cap.Outline DiskSection
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1800000

def Encodes {F N : Type} [Fintype F] [Fintype N] (task : Prop) (x : N → ETR.Point)
    (uses : F → N → Prop) (adj : N → N → Prop) :=
  let pos := ETR.spatial ∘ x
  let face := FaceOn pos uses
  PolyhedralSphere face pos uses adj ∧
  (∀ f, Flags.mass (uses f) ≤ 18) ∧
  (∀ v, Flags.mass (adj v) ≤ 164) ∧
  (task ↔ ∃ d : Development face, d.connected)

namespace Cap.Pins

theorem aligned_size {F V : Type} {a : Fintype V} {p : F → V → Prop}
    (h : ∀ f, @Flags.mass V a (p f) ≤ 18) (b : Fintype V) :
    ∀ f, @Flags.mass V b (p f) ≤ 18 := by
  rwa [Subsingleton.elim b a]

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R] (A : Pins U K R)

def Produced (task : Prop) {j : A.Tile} (sel : Nonroot j → Fin 3)
    (order : Ordinary A.WallIndex sel → Bool) :=
  ∃ (chart : Chart A.WallIndex sel) (x : A.FinalVertices sel → ETR.Point),
    Encodes task x (A.plan.shellUses A.plates.special sel order chart A.foundation A.tile_count)
      (A.plan.shellEdge A.plates.special sel order chart A.foundation A.tile_count)

variable {A} {task : Prop} {j : A.Tile} {sel : Nonroot j → Fin 3}
    {order : Ordinary A.WallIndex sel → Bool} {p : CoreV (Low (R := R)) A.WallIndex A.Bottom sel → V3}
    {ends : Bool → A.WallIndex → Fin 3} {which : Ordinary A.WallIndex sel → Row → Bool → Bool}
    {G : Links A.Tile (Nonroot j)} {M q t L : ℝ} {rank : UnitDisk A.WallIndex sel → ℝ}
    {b : R → V2}

theorem produce (size : ∀ u, Flags.mass (A.plates.uses u) ≤ 18)
    (ready : A.plan.Parameters A.plates.special sel order A.foundation A.tile_count
      p ends which G M q t L rationals rank)
    (same : A.congruent b (outlineFloor p)) (back : A.Paper b → task) (yes : task → A.Paper b)
    (beginAt : task → Starting (splitEdge A.plates.special sel)
      (A.plan.coreFace A.plates.special sel order A.foundation A.tile_count p)
      (A.plan.pin A.plates.special sel order p ends which) t M) :
    A.Produced task sel order := by
  have exchange : A.Original sel p ↔ task := (original_iff same).trans ⟨back,yes⟩
  obtain ⟨chart,x,sphere,iff,arity⟩ := A.integer_bounded A.plan A.ordered sel order A.tile_count
    p ends which G M q t L rank A.complete ready (fun y => beginAt (exchange.mp y)) 18 size
  have poly : PolyhedralSphere
      (A.plan.shellFace A.plates.special sel order chart A.foundation A.tile_count (ETR.spatial ∘ x))
      (ETR.spatial ∘ x)
      (A.plan.shellUses A.plates.special sel order chart A.foundation A.tile_count)
      (A.plan.shellEdge A.plates.special sel order chart A.foundation A.tile_count) :=
    sphereFintype sphere
  have bound := aligned_size (p := A.plan.shellUses A.plates.special sel order chart A.foundation A.tile_count) arity
  refine ⟨chart,x,poly,bound _,?_,exchange.symm.trans iff⟩
  intro v
  rw [neighbors poly v]
  exact Few.mass.mp (A.incident_bound sel order chart size v)

end Cap.Pins
end VertexDecision
