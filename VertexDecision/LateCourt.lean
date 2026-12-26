import VertexDecision.CourtFamily

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Cell Plates WallLine Outline Filter _root_.Topology
open scoped Classical

variable {U K R : Type} {A : Pins U K R} [Fintype R]
variable {D : A.Parameters} {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
variable {δ : ℝ → ℝ} {w : U → ℝ} {ε : ℝ}

omit [Fintype R] in
theorem continuous_curve (h d : ℝ) (b : Bool) (p : A.WallIndex) (i : Bool) :
    Continuous (fun r => D.lifted X pos h r d b p i) := by
  unfold lifted mouthAt Frame.plan slotPoint bend bulge
  fun_prop

variable (g : D.Built X pos δ w ε)
include g

theorem Built.approaches_late :
    A.plan.Approaches A.plates.special (D.low X pos 0) stages
      (fun p => D.low X pos p.2.1) (fun p => D.lifted X pos p.1 p.2.2 p.2.1) := by
  have le : 𝓝[>] (0:ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  constructor
  · intro v s e
    change ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0, D.low X pos d v ∈ s
    exact Eventually.of_forall fun _ =>
      ((g.continuous v).tendsto.mono_left le).eventually e |>.mono
        fun _ h => Eventually.of_forall fun _ => h
  · intro b p k j
    have l := ((g.rising g.limit).1.limits A.plates.special (r := 0) b p k).mono_left le
    have a (h d : ℝ) : Tendsto (fun r => D.lifted X pos h r d b p k) (𝓝[>] 0)
        (𝓝 (D.lifted X pos h 0 d b p k)) :=
      (continuous_curve h d b p k).continuousAt.tendsto.mono_left le
    have c (h : ℝ) := (g.continuous_slot h 0 b p k).tendsto.mono_left le
    exact iterated l (fun h => iterated (c h) (a h))

variable {u : Side A.Tile → V2}

theorem Built.court_late (v : A.plan.RingPlan (D.low X pos 0) u) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
      A.plan.Court A.plates.special (D.low X pos d) u (D.lifted X pos h r d) := by
  have le : 𝓝[>] (0:ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have o := StrictBlocks.oriented (A := A) g.limit.neat.blocks.1
  have t := g.approaches_late.clear o g.simple (mesh_low g.limit.neat.blocks)
  change ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
    Approaches.Safe A.plan A.plates.special (D.low X pos d) (D.lifted X pos h r d) →
    A.plan.Exterior A.plates.special (D.low X pos d) (D.lifted X pos h r d) at t
  have keep := v.persist (U := fun _ => u)
    (fun i => (g.continuous i).tendsto.mono_left le) (fun _ => tendsto_const_nhds)
  filter_upwards [t,g.small] with h a m
  filter_upwards [a,g.keeps,keep] with d y k e
  filter_upwards [y,self_mem_nhdsWithin,(gt_mem_nhds (show (0:ℝ) < 1 from one_pos) :
    ∀ᶠ r : ℝ in 𝓝 0, r < 1).filter_mono le] with r s pr sr
  exact ⟨e,g.simple,mesh_low k.neat.blocks,
    s ⟨StrictBlocks.oriented k.neat.blocks.1,mesh_low k.neat.blocks,
      (g.outward (m r (le_of_lt pr) sr.le) k).1⟩⟩

end VertexDecision.Cap.Pins.Parameters
