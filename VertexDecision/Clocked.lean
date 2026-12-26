import VertexDecision.Tested
import VertexDecision.SampleFinish

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Outline Parameters Patch WallLine DiskSection
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1000000

def stageBits (m b : ℕ) := m + 11000*(m+1) + 336*(45*b) + 212*(45*b) + 12
def precision (m b : ℕ) := 500000000*(stageBits m b+1)
theorem tilt_cost {m : ℕ} {Z : ℝ} (z : SmallRat m Z) : SmallRat (m+10) (DiskArms.tilt Z) := by
  have k : SmallRat 10 1000 := by simpa using SmallRat.nat 1000 (n:=10) (by decide)
  exact ((SmallRat.one 0).div (k.mul z)).mono (by omega)

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R] {A : Pins U K R}
    {task : Prop} {n b m : ℕ} {C M : R → Tilt.P2} {F : U → Tilt.P2} {w : U → ℝ}
    {j : A.Tile} {sel : Nonroot j → Fin 3} {G : Links A.Tile (Nonroot j)}
    {D : A.Parameters} {L Z t ε ρ : ℝ} {x : A.Tile → V2}
    {plan : (Ordinary A.WallIndex sel → Bool) → A.Design sel}

local notation "X" => A.view M F
local notation "P" => A.solid M F
local notation "B" => A.radius (Tilt.real2 ∘ C)
local notation "Markers" => UnitDisk A.WallIndex sel
variable {N : ℕ}
local notation "T" => Sampling.tick N

theorem PricedData.clock (a : A.PricedData task n C M F w)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b)
    (bound : fixedBits n b ≤ m) (prec : precision m b ≤ N)
    (z : D.Tuned X P Tilt.scale w sel B L Z t ε ρ) (cost : D.TuneCost m L Z t ε ρ)
    (hit : A.plan.Hits G sel) (tree : G.Tree) (stock : D.StockPlan X P x plan m) :
    D.Sampled X P Tilt.scale w (plan (D.autoOrder X P x (T 0) (T 1))) B L Z ε ρ
      (T 0) (T 1) (T 2) (T 3) (T 4) := by
  obtain ⟨h,ν,depth,d,r,s,⟨f,k,p⟩,agree,qh,qν,qdepth,qd,qr⟩ := z.select hit tree stock N
  have e := (fixedBits_low n b).trans bound
  have l : m+10 ≤ stageBits m b := by unfold stageBits; omega
  have lt : m ≤ stageBits m b := by omega
  have num := (A.final_counts sel).2
  have card : Nat.card Markers + 1 ≤ stageBits m b := by unfold stageBits; omega
  have lim : m+Parameters.planBits A sel m ≤ stageBits m b := by
    have eq := planBits_exact sel m
    unfold stageBits
    omega
  have pos := a.fixed_twin capacity qd
  let o : Ordinary A.WallIndex sel → Bool := D.autoOrder X P x h ν
  have sm : 1 ≤ m := by omega
  have paired := (stock.twin cost.wall (fun i => (pos i).1.mono bound)
    (fun i => (pos i).2.mono bound) ((Tilt.scale_twin qd).mono (by omega))
    (qh.mono sm) (qν.mono sm) (qdepth.mono sm) (qr.mono sm) o).mono lim
  have q := bound.trans lt
  have test : Agrees s (3000000*(stageBits m b+1)) :=
    agree.mono (by unfold precision at prec; omega)
  have order := paired.auto (fun i => (a.fixed_position capacity i).1.mono q)
    (fun i => (a.fixed_position capacity i).2.mono q) (stock.ready o).1 test
  rw [← order]
  have hp := Sampling.tick_pos N 3
  have u := a.stand (d:=d) (d':=T 3) (n:=stageBits m b) (s:=s)
    f.upright hp paired.view paired.base test (by omega)
  exact paired.sample (cost.mono lt) (fun i => (a.width i).mono (by omega))
    ((a.fixed_radius capacity).mono q) ((tilt_cost cost.scale).mono l) card agree
    prec z hit tree u f k p

end VertexDecision.Cap.Pins
