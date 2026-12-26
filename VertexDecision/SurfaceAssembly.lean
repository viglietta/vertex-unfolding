import VertexDecision.FinalShape
import VertexDecision.SimultaneousStage

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare WallLine Outline Patch Filter _root_.Topology Separation Transverse
open scoped Classical
open Plates DiskSection
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1100000

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    {D : A.Parameters} {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
    {δ : ℝ → ℝ} {w : U → ℝ} {B L M ε ρ t h ν depth d r : ℝ}
    {j : A.Tile} {sel : Nonroot j → Fin 3} {S : A.Design sel}
    {G : Links A.Tile (Nonroot j)} {τ : A.Lift sel} {C : Cladding A.WallIndex sel}
local notation "Markers" => UnitDisk A.WallIndex sel
local notation "Joint" => SurfaceE A.WallIndex sel
local notation "V" => D.platform X pos δ S h ν d r
local notation "Floor" => joined S.order (pos d) V C
local notation "RimAt" => rimPos sel (assign (pos d) V C)
local notation "Cut" => splitEdge A.plates.special sel

theorem Works.finish {task : Prop} {b : R → V2}
    (a : D.Works X pos δ w S B L M ε ρ h ν depth d r)
    (z : D.Tuned X pos δ w sel B L M t ε ρ)
    (f : D.Prepared X pos S) (hit : A.plan.Hits G sel) (tree : G.Tree)
    (qh : ScalarQ h) (qn : ScalarQ ν) (qp : ScalarQ depth) (qd : ScalarQ d) (qr : ScalarQ r)
    (size : ∀ u, Flags.mass (A.plates.uses u) ≤ 18) (bound : 1 ≤ B)
    (cong : A.congruent b (pos d)) (back : A.Paper b → task)
    (front : task → A.Western b B) :
    A.Produced task sel S.order := by
  obtain ⟨τ,C,deck⟩ := a.1.exists_deck
  obtain ⟨which,rank,_,params⟩ := a.1.install z deck f hit tree qh qn qp qd qr (a.2 τ C deck)
  have yes (q : task) : A.Paper b := by
    obtain ⟨g,hh,_⟩ := front q
    exact ⟨g,hh⟩
  refine produce size params cong back yes ?_
  intro q
  exact deck.placed.launch z.built a.1.aligned a.1.upright a.1.safe (by linarith [a.1.upper])
    bound a.1.tall (front q) cong (by linarith [z.big]) (a.1.clear z deck) z.long

end VertexDecision.Cap.Pins.Parameters

namespace VertexDecision.Cap.Pins
open Flare Outline Parameters
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1000000

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R] {A : Pins U K R}

theorem Prepared.produce {task : Prop} (m : A.Prepared task 18)
    {j : A.Tile} {sel : Nonroot j → Fin 3} {G : Links A.Tile (Nonroot j)}
    (hit : A.plan.Hits G sel) (tree : G.Tree) :
    ∃ order, A.Produced task sel order := by
  obtain ⟨size,w,b,X,pos,B,up,same,bound,back,front⟩ := m
  obtain ⟨D,L,M,t,ε,ρ,z⟩ := tune up sel B
  obtain ⟨S,h,ν,depth,d,r,f,qh,qn,qp,qd,qr,all⟩ := z.rational hit tree
  exact ⟨S.order,all.finish z f hit tree qh qn qp qd qr size bound (same d) back front⟩

theorem Prepared.surface {task : Prop} (m : A.Prepared task 18) :
    ∃ (sel : Nonroot A.plan.root → Fin 3) (order : Ordinary A.WallIndex sel → Bool), A.Produced task sel order := by
  obtain ⟨G,sel,tree,hit,_⟩ := A.plan.generate A.plates.special A.tile_count
  exact ⟨sel,m.produce hit tree⟩

end VertexDecision.Cap.Pins
