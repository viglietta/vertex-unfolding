import VertexDecision.Clocked

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Outline Parameters Patch WallLine DiskSection
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1000000

def parameterBits (m b : ℕ) := (precision m b+1)^5

def fieldBits (n m b : ℕ) :=
  m + treeBits n (45*b) (4*b) (4*b) (parameterBits m b) + 3*parameterBits m b + 2

def inputBits (n m b : ℕ) := roofBits (fieldBits n m b) m (45*b) + 212*(45*b)+1
def finalBits (n b : ℕ) := coordinateBudget (inputBits n (fixedBits n b) b) (45*b)

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R] {A : Pins U K R}
    {task : Prop} {n b m : ℕ} {C M : R → Tilt.P2} {F : U → Tilt.P2} {w : U → ℝ}
    {j : A.Tile} {sel : Nonroot j → Fin 3} {G : Links A.Tile (Nonroot j)}
    {D : A.Parameters} {L Z t ε ρ : ℝ} {x : A.Tile → V2}
    {plan : (Ordinary A.WallIndex sel → Bool) → A.Design sel}

local notation "X" => A.view M F
local notation "P" => A.solid M F
local notation "B" => A.radius (Tilt.real2 ∘ C)
local notation "Markers" => UnitDisk A.WallIndex sel
local notation "N" => precision m b
local notation "T" => Sampling.tick (precision m b)

theorem PricedData.chosen (a : A.PricedData task n C M F w)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b)
    (bound : fixedBits n b ≤ m)
    (z : D.Tuned X P Tilt.scale w sel B L Z t ε ρ) (cost : D.TuneCost m L Z t ε ρ)
    (hit : A.plan.Hits G sel) (tree : G.Tree) (stock : D.StockPlan X P x plan m) :
    A.ProducedWithin task (inputBits n m b) sel
      (plan (D.autoOrder X P x (T 0) (T 1))).order := by
  have c := a.clock capacity bound le_rfl z cost hit tree stock
  have q (i : ℕ) (e : i ≤ 4) : SmallRat (parameterBits m b) (T i) :=
    Sampling.tick_bits N e
  have pos := a.polynomial capacity (q 3 (by decide))
  have lm : m ≤ inputBits n m b := by unfold inputBits roofBits; omega
  refine c.finish z hit tree a.size (A.radius_one _) (a.same _) a.extract a.provide
    (cost.scale.mono lm) (cost.height.mono lm) ?_ ?_
  · have size := (A.final_counts sel).2
    unfold inputBits
    omega
  intro τ E deck y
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

theorem Priced.produce_bounded (a : A.Priced task n)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b)
    (sel : Nonroot j → Fin 3) (hit : A.plan.Hits G sel) (tree : G.Tree) :
    ∃ order, A.ProducedWithin task (inputBits n (fixedBits n b) b) sel order := by
  obtain ⟨C,M,F,w,data⟩ := a
  obtain ⟨D,L,Z,t,ε,ρ,z,cost⟩ := data.tune capacity sel
  have zero := data.fixed_position capacity
  obtain ⟨x,plan,stock⟩ := z.built.plan sel cost.wall (fun i => (zero i).1) (fun i => (zero i).2)
  exact ⟨_,data.chosen capacity le_rfl z cost hit tree stock⟩

end VertexDecision.Cap.Pins
