import VertexDecision.OuterLimit
import VertexDecision.RingLimit
import VertexDecision.CourtPlan
import VertexDecision.SlotFamily

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Plane Cell Plates WallLine Outline Filter _root_.Topology
open scoped Classical

variable {U K R : Type} {A : Pins U K R} [Fintype R]

theorem mesh_low {Y : Belt R → V2} (g : A.grid.CleanPlan Y) : A.plan.LowMesh Y := by
  intro s j
  rw [A.plan.block_range,A.plan.block_range,grid_range,grid_range]
  exact g.triangles _ _

theorem iterated {I J Z : Type} [TopologicalSpace Z] {F : Filter I} {G : Filter J}
    {f : I → Z} {z : Z} {g : I → J → Z}
    (u : Tendsto f F (𝓝 z)) (v : ∀ i, Tendsto (g i) G (𝓝 (f i))) :
    Tendsto (fun p => g p.1 p.2) (F.curry G) (𝓝 z) := by
  intro s k
  obtain ⟨t,h,l,r⟩ := mem_nhds_iff.mp k
  exact (u.eventually (l.mem_nhds r)).mono fun i e =>
    (v i).eventually (mem_of_superset (l.mem_nhds e) h)

namespace Parameters

variable {D : A.Parameters} {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
variable {δ : ℝ → ℝ} {w : U → ℝ} {ε : ℝ}

omit [Fintype R] in
theorem continuous_bend (h : ℝ) (b : Bool) (p : A.WallIndex) (i : Bool) :
    Continuous (fun r => D.lifted X pos h r 0 b p i) := by
  unfold lifted mouthAt Frame.plan slotPoint bend bulge
  fun_prop

def stages := (𝓝[>] (0:ℝ)).curry ((𝓝[>] (0:ℝ)).curry (𝓝[>] (0:ℝ)))

variable (g : D.Built X pos δ w ε)
include g

theorem Built.approaches :
    A.plan.Approaches A.plates.special (D.low X pos 0) stages
      (fun p => D.low X pos p.2.2) (fun p => D.lifted X pos p.1 p.2.1 p.2.2) := by
  constructor
  · intro v
    have h := (g.continuous v).tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    intro s e
    change ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ d : ℝ in 𝓝[>] 0, D.low X pos d v ∈ s
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => h e
  · intro b p k j
    have l := ((g.rising g.limit).1.limits A.plates.special (r := 0) b p k).mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    have a (h : ℝ) : Tendsto (fun r => D.lifted X pos h r 0 b p k) (𝓝[>] 0)
        (𝓝 (D.lifted X pos h 0 0 b p k)) :=
      (continuous_bend h b p k).continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    have c (h r : ℝ) := (g.continuous_slot h r b p k).tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    exact iterated l (fun h => iterated (a h) (c h))

theorem Built.outer :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ d : ℝ in 𝓝[>] 0,
      A.plan.Exterior A.plates.special (D.low X pos d) (D.lifted X pos h r d) := by
  have o := StrictBlocks.oriented (A := A) g.limit.neat.blocks.1
  have t := g.approaches.clear o g.simple (mesh_low g.limit.neat.blocks)
  change ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ d : ℝ in 𝓝[>] 0,
    Approaches.Safe A.plan A.plates.special (D.low X pos d) (D.lifted X pos h r d) →
    A.plan.Exterior A.plates.special (D.low X pos d) (D.lifted X pos h r d) at t
  filter_upwards [t,g.small] with h a m
  filter_upwards [a,self_mem_nhdsWithin,(gt_mem_nhds (show (0:ℝ) < 1 from one_pos) :
    ∀ᶠ r : ℝ in 𝓝 0, r < 1).filter_mono (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)] with r y pr sr
  filter_upwards [y,g.keeps] with d s k
  exact s ⟨StrictBlocks.oriented k.neat.blocks.1,mesh_low k.neat.blocks,
    (g.outward (m r (le_of_lt pr) sr.le) k).1⟩

variable {u : Side A.Tile → V2}

theorem Built.court (v : A.plan.RingPlan (D.low X pos 0) u) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ d : ℝ in 𝓝[>] 0,
      A.plan.Court A.plates.special (D.low X pos d) u (D.lifted X pos h r d) := by
  have keep := v.persist (U := fun _ => u)
    (fun i => (g.continuous i).tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
    (fun _ => tendsto_const_nhds)
  filter_upwards [g.outer] with h a
  filter_upwards [a] with r b
  filter_upwards [b,g.keeps,keep] with d c k e
  exact ⟨e,g.simple,mesh_low k.neat.blocks,c⟩

end Parameters
end VertexDecision.Cap.Pins
