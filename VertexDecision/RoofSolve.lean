import VertexDecision.RoofReady

namespace VertexDecision.Sampling

def rational (N i : ℕ) := ((2:ℚ)^((N+1)^(i+1)))⁻¹

@[simp] theorem real (N i : ℕ) : (rational N i:ℝ) = tick N i := by
  simp [rational,tick]

end VertexDecision.Sampling

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Outline Parameters Patch WallLine DiskSection
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1000000

open Patch.Select Patch.GridSweep

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R] {A : Pins U K R}
    {task : Prop} {n b m : ℕ} {C M : R → Tilt.P2} {F : U → Tilt.P2} {w : U → ℝ}
    {j : A.Tile} {sel : Nonroot j → Fin 3} {G : Links A.Tile (Nonroot j)}
    {D : A.Parameters} {L Z t ε ρ : ℝ}


local notation "X" => A.view M F
local notation "P" => A.solid M F
local notation "B" => A.radius (Tilt.real2 ∘ C)
local notation "Markers" => UnitDisk A.WallIndex sel
local notation "N" => precision m b
local notation "T" => Sampling.tick (precision m b)

theorem PricedData.deliver (a : A.PricedData task n C M F w)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b)
    (bound : fixedBits n b ≤ m)
    (z : D.Tuned X P Tilt.scale w sel B L Z t ε ρ) (cost : D.TuneCost m L Z t ε ρ)
    (hit : A.plan.Hits G sel) (tree : G.Tree) [DecidableEq (Ordinary A.WallIndex sel)]
    {q : RecipeAt A sel} (k : D.Matches X P q)
    {u v : HeaderAt A}
    (old : D.Configuration X P Tilt.scale (T 0) (T 1) 0 0 u)
    (new : D.Configuration X P Tilt.scale (T 0) (T 1) (T 3) (T 4) v)
    {fixed : Join j A.WallIndex → Cap.Triangle (Plates.Belt R) A.Tile A.WallIndex}
    (ok : ∀ i, fixed i = A.plan.roof A.plates.special (Cap.chosen sel i))
    (rows : List (Check (Ordinary A.WallIndex sel) (Join j A.WallIndex))) (full : ∀ l, l ∈ rows)
    (init : Fin (A.sizeGrid sel)) (base : A.Bottom → Space)
    (bottom : ∀ i, xyz (base i) = P (T 3) i) :
    let p := 20*(m+1)
    let o := u.switches q p
    let Y := v.table q p o fixed (A.sizeGrid sel)
    let τ := GridSweep.sweep Y.score rows init q.steps
    A.ReadyRun task (inputBits n m b) sel G o
      (xyz ∘ v.core q p o (Sampling.rational N 2) τ base) Z t := by
  intro p o Y τ
  have zero := a.fixed_position capacity
  have stock := k.stock z.built cost.wall (fun i => (zero i).1.mono bound)
    (fun i => (zero i).2.mono bound)
  have e : o = D.autoOrder X P (cast2 ∘ q.centers p) (T 0) (T 1) :=
    old.switches k p
  have data : D.TableAt X P Tilt.scale (compile q p (D.autoOrder X P (cast2 ∘ q.centers p)
      (T 0) (T 1))) (T 0) (T 1) (T 3) (T 4) Y := by
    rw [← e]
    exact new.table k p o ok
  have c := a.run capacity bound le_rfl z cost hit tree stock data rows full q.steps k.steps init
  rw [← e] at c
  have q (i : ℕ) (e : i ≤ 4) : SmallRat (parameterBits m b) (T i) :=
    Sampling.tick_bits N e
  have pos := a.polynomial capacity (q 3 (by decide))
  have lm : m ≤ inputBits n m b := by unfold inputBits roofBits; omega
  refine c.ready z hit tree (A.radius_one _) (a.same _) a.extract a.provide
    (cost.scale.mono lm) (cost.height.mono lm) ?_ ?_ ?_
  · have size := (A.final_counts sel).2
    unfold inputBits
    omega
  · intro E deck y
    have w := new.core k p o τ (Sampling.rational N 2) base bottom (C := E)
    rw [Sampling.real] at w
    exact w deck y
  intro E deck y
  have lo : m ≤ fieldBits n m b := by unfold fieldBits; omega
  have hi : 3*parameterBits m b+2 ≤ fieldBits n m b := by unfold fieldBits; omega
  have mid : treeBits n (45*b) (4*b) (4*b) (parameterBits m b) ≤ fieldBits n m b :=
    by unfold fieldBits; omega
  have one : parameterBits m b ≤ fieldBits n m b := by omega
  have res := stock.assigned (cost.wall.mono lo) (fun i => (pos i).1.mono mid)
    (fun i => (pos i).2.mono mid) ((Tilt.scale_cost (q 3 (by decide))).mono hi)
    ((q 0 (by decide)).mono one) ((q 1 (by decide)).mono one)
    ((q 2 (by decide)).mono one) ((q 4 (by decide)).mono one) deck y
  apply res.mono
  unfold inputBits roofBits
  omega


end VertexDecision.Cap.Pins
