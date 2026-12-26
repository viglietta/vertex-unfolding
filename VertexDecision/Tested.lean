import VertexDecision.AutoOrder
import VertexDecision.Sampled
import VertexDecision.PricedTune

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Patch Separation Slice Filter _root_.Topology
open scoped Classical
set_option synthInstance.maxSize 16384
open DiskSection
set_option maxHeartbeats 1000000

variable {U K R : Type} {A : Pins U K R} [Fintype R]
    {D : A.Parameters} {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
    {δ : ℝ → ℝ} {w : U → ℝ} {B L M ε ρ t h ν depth d r : ℝ}
    {j : A.Tile} {sel : Nonroot j → Fin 3} {S : A.Design sel}
    {s : Seeds} {h' ν' depth' d' r' : ℝ} {n N : ℕ}

variable [Fintype U] [Fintype K]
    {G : Links A.Tile (Nonroot j)} {τ : A.Lift sel} {C : Cladding A.WallIndex sel}
local notation "Markers" => UnitDisk A.WallIndex sel
local notation "V" => D.platform X pos δ S h ν d r
local notation "Floor" => joined S.order (pos d) V C
local notation "RimAt" => rimPos sel (assign (pos d) V C)
local notation "Cut" => splitEdge A.plates.special sel

variable {x : A.Tile → V2} {plan : (Ordinary A.WallIndex sel → Bool) → A.Design sel}

def Tests (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (δ : ℝ → ℝ) (w : U → ℝ) (S : A.Design sel) (B L M ε ρ h ν depth d r : ℝ) :=
  D.Fixed X pos δ w S B L M ε ρ h ν depth d r ∧
  D.SetUp X pos S h ν depth d r ∧
  D.AngleSigns X pos δ S h ν depth d r (DiskArms.tilt M)

theorem Tuned.tested (z : D.Tuned X pos δ w sel B L M t ε ρ)
    (hit : A.plan.Hits G sel) (tree : G.Tree) (stock : D.StockPlan X pos x plan n) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ᶠ depth : ℝ in 𝓝[>] 0,
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
        D.Tests X pos δ w (plan (D.autoOrder X pos x h ν)) B L M ε ρ h ν depth d r := by
  have mp : 0 < M := by linarith only [z.big]
  have p : 0 < DiskArms.tilt M := by unfold DiskArms.tilt; positivity
  have all := eventually_all.mpr fun o => z.fix (stock.ready o).2.2 hit tree
  have use := eventually_all.mpr fun o => z.built.setUp (stock.ready o).2.2 z.bend
  filter_upwards [stock.autoSigns z.built p,all,use] with h a b c
  filter_upwards [a,eventually_all.mpr b,eventually_all.mpr c] with ν k l m
  let o : Ordinary A.WallIndex sel → Bool := D.autoOrder X pos x h ν
  filter_upwards [k,l o,m o] with depth y i j
  filter_upwards [y,i,j] with d e f g
  exact f.and (g.and e)

open Sampling

theorem Tuned.select (z : D.Tuned X pos δ w sel B L M t ε ρ)
    (hit : A.plan.Hits G sel) (tree : G.Tree) (stock : D.StockPlan X pos x plan n) (N : ℕ) :
    ∃ h ν depth d r, ∃ s : Seeds,
      D.Tests X pos δ w (plan (D.autoOrder X pos x h ν)) B L M ε ρ h ν depth d r ∧
      Agrees s N ∧ Twin s 1 h (Sampling.tick N 0) ∧ Twin s 1 ν (Sampling.tick N 1) ∧ Twin s 1 depth (Sampling.tick N 2) ∧
      Twin s 1 d (Sampling.tick N 3) ∧ Twin s 1 r (Sampling.tick N 4) := by
  exact Sampling.replace N (z.tested hit tree stock)

end VertexDecision.Cap.Pins.Parameters
