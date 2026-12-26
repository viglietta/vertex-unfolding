import VertexDecision.ClearStrips
import VertexDecision.TwinAngles
import VertexDecision.FoldedChoice
import VertexDecision.LateBend
import VertexDecision.UpperOverlay

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Patch Separation Slice Filter _root_.Topology

open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} {A : Pins U K R} [Fintype R] (D : A.Parameters)
variable (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
variable {j : A.Tile} {sel : Nonroot j → Fin 3}

variable {D X pos} {S : A.Design sel} {δ : ℝ → ℝ} {w : U → ℝ} {ε h ν depth d r : ℝ}

variable {x : A.Tile → V2} {η : ℝ}

variable {n m : ℕ} {τ : A.Lift sel}

variable {s : Seeds} {h' ν' depth' d' r' : ℝ}


structure Staged (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (S : A.Design sel) (h ν d r : ℝ) : Prop where
  positive : 0 < ν
  small : ν < 1
  rails : A.Safe (D.yard X pos h r d)
  strips : A.plan.ClearStrips A.plates.special (D.low X pos d) (D.lifted X pos h r d)
  ring : A.plan.RingPlan (D.low X pos d) (D.centers X pos S ν d)
  bent : A.Folded (X d) (pos d) D.H (D.low X pos d)

theorem Built.staged [Fintype U] (g : D.Built X pos δ w ε) (f : D.Prepared X pos S)
    (bend0 : A.Folded (X 0) (pos 0) D.H (D.low X pos 0)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
      D.Staged X pos S h ν d r := by
  have le : 𝓝[>] (0:ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have p := StrictBlocks.oriented (A := A) g.limit.neat.blocks.1
  have t := g.approaches_late.strips p g.simple (mesh_low g.limit.neat.blocks)
  change ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
    A.plan.ClearStrips A.plates.special (D.low X pos d) (D.lifted X pos h r d) at t
  filter_upwards [g.steady.filter_mono le,t,g.overlay f] with h a b c
  filter_upwards [c] with ν k
  filter_upwards [a.self_of_nhds.filter_mono le,b,k,(g.folds bend0).filter_mono le] with d e t0 t1 t2
  have safe : ∀ᶠ r : ℝ in 𝓝 0, A.Safe (D.yard X pos h r d) := by
    apply e.keep
    intro x
    change ContinuousAt (fun r => D.yard X pos h r d x) 0
    rcases x with b|v|⟨v,b,i⟩
    · exact continuousAt_const
    · exact continuousAt_const
    · let C := A.fence (X d) (pos d) (D.low X pos d) D.H v
      change ContinuousAt (fun r => C.plan (slotPoint b i (D.ratesOn v) h r)) 0
      unfold Frame.plan slotPoint bend bulge
      fun_prop
  filter_upwards [safe.filter_mono le,t0,t1] with r u v z
  exact ⟨z.1.positive,z.1.small,u,v,z.2.2.court.ring,t2⟩

theorem Staged.overlay (a : D.Staged X pos S h ν d r) (g : D.Built X pos δ w ε)
    (k : D.Aligned X pos ε d) (u : A.Upright (X d) (pos d) (δ d) w)
    (s : ∀ i, Small (D.rate i) h r) :
    A.plan.Overlay A.plates.special (D.low X pos d) (D.centers X pos S ν d)
      (D.lifted X pos h r d) (D.dips X pos S h ν d r) (δ d) (D.platform X pos δ S h ν d r) := by
  have e := mesh_low k.neat.blocks
  have t := (g.rising k).1
  have v := a.strips.exterior (StrictBlocks.oriented k.neat.blocks.1) g.simple e (g.outward s k).1
  exact peak_overlay t s u.positive ⟨a.ring,g.simple,e,v⟩
    (fun b p => wedge_fan (t.slot_turn _ s a.ring.toHubs b p) a.positive a.small)

theorem Staged.cluster [Fintype U] (a : D.Staged X pos S h ν d r) (g : D.Built X pos δ w ε)
    (k : D.Aligned X pos ε d) (u : A.Upright (X d) (pos d) (δ d) w)
    (s : ∀ i, Small (D.rate i) h r) (p : 0 < r) : A.Cluster (D.yard X pos h r d) :=
  (Pins.rails u.toDrawing k.neat (g.correct k) (fun v => s (A.plates.mark.symm v))
    p a.rails).assemble a.rails.1.remote

end VertexDecision.Cap.Pins.Parameters
