import VertexDecision.OrdinaryPolicyInteger
import VertexDecision.StripBuildResult

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Outline DiskSection
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 900000

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R] (A : Pins U K R)

def LinkedOutput (task : Prop) (l : ℕ) {j : A.Tile} (sel : Nonroot j → Fin 3)
    (order : Ordinary A.WallIndex sel → Bool) :=
  let inc := A.strip.shellUses A.plates.special sel order
  let adj := A.strip.shellEdge A.plates.special sel order
  ∃ (chart : Chart A.WallIndex sel) (x : A.FinalVertices sel → ETR.Point),
    ETR.CoordBound x (coordinateBudget l (Fintype.card R)) ∧
    Encodes task x (inc chart A.stripBase A.tile_count) (adj chart A.stripBase A.tile_count) ∧
    (task ↔ Rim.Opens (ETR.spatial ∘ x) (inc chart A.stripBase A.tile_count)
      (adj chart A.stripBase A.tile_count))

variable {A} {task : Prop} {j : A.Tile} {sel : Nonroot j → Fin 3}
    {order : Ordinary A.WallIndex sel → Bool} {p : CoreV (Low (R := R)) A.WallIndex A.Bottom sel → V3}
    {ends : Bool → A.WallIndex → Fin 3} {which : Ordinary A.WallIndex sel → Row → Bool → Bool}
    {G : Links A.Tile (Nonroot j)} {M q t L : ℝ} {rank : UnitDisk A.WallIndex sel → ℝ}
    {b : R → V2}

theorem produce_linked (size : ∀ u, Flags.mass (A.plates.uses u) ≤ 18)
    (ready : A.strip.Parameters A.plates.special sel order A.stripBase A.tile_count
      p ends which G M q t L rationals rank)
    (same : A.congruent b (outlineFloor p)) (back : A.Paper b → task) (yes : task → A.Paper b)
    (beginAt : task → Starting (splitEdge A.plates.special sel)
      (A.strip.coreFace A.plates.special sel order A.stripBase A.tile_count p)
      (A.strip.pin A.plates.special sel order p ends which) t M) {l : ℕ} (price : Prices l p M q t rank) :
    A.LinkedOutput task l sel order := by
  have exchange : A.Original sel p ↔ task := (original_iff same).trans ⟨back,yes⟩
  obtain ⟨chart,x,sphere,iff,opens,arity,bits⟩ := A.integer_opens A.strip A.strip_order sel order A.tile_count
    p ends which G M q t L rank A.strip_complete ready (fun y => beginAt (exchange.mp y)) 18 size price
  have poly : PolyhedralSphere
      (A.strip.shellFace A.plates.special sel order chart A.stripBase A.tile_count (ETR.spatial ∘ x))
      (ETR.spatial ∘ x)
      (A.strip.shellUses A.plates.special sel order chart A.stripBase A.tile_count)
      (A.strip.shellEdge A.plates.special sel order chart A.stripBase A.tile_count) :=
    sphereFintype sphere
  have bound := aligned_size
    (p := A.strip.shellUses A.plates.special sel order chart A.stripBase A.tile_count) arity
  have cost := fit_coordinate_budget (A.final_counts sel).1 (A.final_counts sel).2 bits
  refine ⟨chart,x,cost,⟨poly,bound _,?_,exchange.symm.trans iff⟩,exchange.symm.trans opens⟩
  intro v
  rw [neighbors poly v]
  exact Few.mass.mp (A.strip_legacy sel order chart size v)

end VertexDecision.Cap.Pins
