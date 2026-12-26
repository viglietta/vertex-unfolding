import VertexDecision.Clocked
import VertexDecision.SweepSample

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Outline Parameters Patch WallLine DiskSection
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1000000

open Patch.GridSweep Filter _root_.Topology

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

theorem PricedData.run (a : A.PricedData task n C M F w)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b)
    (bound : fixedBits n b ≤ m) (prec : precision m b ≤ N)
    (z : D.Tuned X P Tilt.scale w sel B L Z t ε ρ) (cost : D.TuneCost m L Z t ε ρ)
    (hit : A.plan.Hits G sel) (tree : G.Tree) (stock : D.StockPlan X P x plan m)
    [DecidableEq (Ordinary A.WallIndex sel)]
    {Y : GridTables A sel} (data : D.TableAt X P Tilt.scale (plan (D.autoOrder X P x (T 0) (T 1)))
      (T 0) (T 1) (T 3) (T 4) Y)
    (rows : List (Check (Ordinary A.WallIndex sel) (Join j A.WallIndex))) (full : ∀ l, l ∈ rows)
    (steps : List (Ordinary A.WallIndex sel)) (covers : ∀ i, i ∈ steps)
    (init : Fin (A.sizeGrid sel)) :
    D.Executed X P Tilt.scale w (plan (D.autoOrder X P x (T 0) (T 1))) B L Z ε ρ
      (T 0) (T 1) (T 2) (T 3) (T 4) (GridSweep.sweep Y.score rows init steps) := by
  have control : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ᶠ depth : ℝ in 𝓝[>] 0,
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
        D.Tests X P Tilt.scale w (plan (D.autoOrder X P x h ν)) B L Z ε ρ h ν depth d r ∧
        D.Sortable X P Tilt.scale (plan (D.autoOrder X P x h ν)) Z h ν depth d r := by
    have all := eventually_all.mpr fun o => z.built.sortable (stock.ready o).2.2 z.big
    filter_upwards [z.tested hit tree stock,all] with h p q
    filter_upwards [p,eventually_all.mpr q] with ν p q
    filter_upwards [p,q (D.autoOrder X P x h ν)] with depth p q
    filter_upwards [p,q] with d p q
    exact p.and q
  obtain ⟨h,ν,depth,d,r,s,⟨⟨f,k,p⟩,sort⟩,agree,qh,qν,qdepth,qd,qr⟩ :=
    Sampling.replace N control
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
  rw [← order] at data ⊢
  have hp := Sampling.tick_pos N 3
  have u := a.stand (d:=d) (d':=T 3) (n:=stageBits m b) (s:=s)
    f.upright hp paired.view paired.base test (by omega)
  exact paired.sweep (cost.mono lt) (fun i => (a.width i).mono (by omega))
    ((a.fixed_radius capacity).mono q) ((tilt_cost cost.scale).mono l) card agree
    prec z hit tree u f k p sort data rows full steps covers init

end VertexDecision.Cap.Pins
