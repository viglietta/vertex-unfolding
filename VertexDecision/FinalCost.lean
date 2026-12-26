import VertexDecision.DiskCost
import VertexDecision.FinalShape

noncomputable section
namespace VertexDecision
open Flare Cap Cap.Outline DiskSection
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 620000

theorem ETR.CoordBound.mono {V : Type} {x : V → ETR.Point} {m n : ℕ}
    (h : ETR.CoordBound x m) (k : m ≤ n) : ETR.CoordBound x n := by
  have p : (2:ℤ)^m ≤ 2^n := pow_le_pow_right₀ (by norm_num) k
  exact fun i => ⟨(h i).1.trans p,(h i).2.1.trans p,(h i).2.2.trans p⟩

namespace Cap.Pins

def coordinateBudget (l r : ℕ) :=
  diskBits l (212*r)*(6789*r*3)+diskBits l (212*r)

theorem coordinateBudget.mono {l m u v : ℕ} (a : l ≤ m) (b : u ≤ v) :
    coordinateBudget l u ≤ coordinateBudget m v := by
  unfold coordinateBudget diskBits
  gcongr

theorem fit_coordinate_budget {V D : Type} {inst : Fintype V}
    {l r : ℕ} {x : V → ETR.Point} (vertices : Nat.card V ≤ 6789*r) (disks : Nat.card D ≤ 212*r)
    (h : ETR.CoordBound x (@Dilation.outputBits V inst (diskBits l (Nat.card D)))) :
    ETR.CoordBound x (coordinateBudget l r) := by
  rw [@Nat.card_eq_fintype_card V inst] at vertices
  apply h.mono
  unfold Dilation.outputBits coordinateBudget diskBits
  gcongr

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R] (A : Pins U K R)

def ProducedWithin (task : Prop) (l : ℕ) {j : A.Tile} (sel : Nonroot j → Fin 3)
    (order : Ordinary A.WallIndex sel → Bool) :=
  ∃ (chart : Chart A.WallIndex sel) (x : A.FinalVertices sel → ETR.Point),
    ETR.CoordBound x (coordinateBudget l (Fintype.card R)) ∧
    Encodes task x (A.plan.shellUses A.plates.special sel order chart A.foundation A.tile_count)
      (A.plan.shellEdge A.plates.special sel order chart A.foundation A.tile_count)

variable {A} {task : Prop} {j : A.Tile} {sel : Nonroot j → Fin 3}
    {order : Ordinary A.WallIndex sel → Bool} {p : CoreV (Low (R := R)) A.WallIndex A.Bottom sel → V3}
    {ends : Bool → A.WallIndex → Fin 3} {which : Ordinary A.WallIndex sel → Row → Bool → Bool}
    {G : Links A.Tile (Nonroot j)} {M q t L : ℝ} {rank : UnitDisk A.WallIndex sel → ℝ}
    {b : R → V2}

theorem final_counts (A : Pins U K R) {j : A.Tile} (sel : Nonroot j → Fin 3) :
    Nat.card (A.FinalVertices sel) ≤ 6789*Fintype.card R ∧
    Nat.card (UnitDisk A.WallIndex sel) ≤ 212*Fintype.card R := by
  have dw := A.disks_size sel
  have vw := A.vertices_exact sel
  rw [← Nat.card_eq_fintype_card] at vw
  omega

theorem produce_sized (size : ∀ u, Flags.mass (A.plates.uses u) ≤ 18)
    (ready : A.plan.Parameters A.plates.special sel order A.foundation A.tile_count
      p ends which G M q t L rationals rank)
    (same : A.congruent b (outlineFloor p)) (back : A.Paper b → task) (yes : task → A.Paper b)
    (beginAt : task → Starting (splitEdge A.plates.special sel)
      (A.plan.coreFace A.plates.special sel order A.foundation A.tile_count p)
      (A.plan.pin A.plates.special sel order p ends which) t M) {l : ℕ} (price : Prices l p M q t rank) :
    A.ProducedWithin task l sel order := by
  have exchange : A.Original sel p ↔ task := (original_iff same).trans ⟨back,yes⟩
  obtain ⟨chart,x,sphere,iff,arity,bits⟩ := A.integer_costed A.plan A.ordered sel order A.tile_count
    p ends which G M q t L rank A.complete ready (fun y => beginAt (exchange.mp y)) 18 size price
  have poly : PolyhedralSphere
      (A.plan.shellFace A.plates.special sel order chart A.foundation A.tile_count (ETR.spatial ∘ x))
      (ETR.spatial ∘ x)
      (A.plan.shellUses A.plates.special sel order chart A.foundation A.tile_count)
      (A.plan.shellEdge A.plates.special sel order chart A.foundation A.tile_count) :=
    sphereFintype sphere
  have bound := aligned_size (p := A.plan.shellUses A.plates.special sel order chart A.foundation A.tile_count) arity
  have cost := fit_coordinate_budget (A.final_counts sel).1 (A.final_counts sel).2 bits
  refine ⟨chart,x,cost,poly,bound _,?_,exchange.symm.trans iff⟩
  intro v
  rw [neighbors poly v]
  exact Few.mass.mp (A.incident_bound sel order chart size v)

end Cap.Pins
end VertexDecision
