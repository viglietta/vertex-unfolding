import VertexDecision.DistinctMark

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Patch Separation Slice Filter _root_.Topology
open VertexDecision.Transverse
open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} {A : Pins U K R} [Fintype R] (D : A.Parameters)
variable (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
variable {j : A.Tile} {sel : Nonroot j → Fin 3}

variable {D X pos} {S : A.Design sel} {δ : ℝ → ℝ} {w : U → ℝ} {ε h ν depth d r : ℝ}

theorem Built.overlay (g : D.Built X pos δ w ε) (f : D.Prepared X pos S) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
      D.SmallRim S h ν X pos ∧ (∀ j, Small (D.rate j) h r) ∧
      A.plan.Overlay A.plates.special (D.low X pos d) (D.centers X pos S ν d)
        (D.lifted X pos h r d) (D.dips X pos S h ν d r) (δ d)
        (D.platform X pos δ S h ν d r) := by
  have le : 𝓝[>] (0:ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have o := StrictBlocks.oriented (A := A) g.limit.neat.blocks.1
  have t := g.approaches_late.clear o g.simple (mesh_low g.limit.neat.blocks)
  change ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
    Approaches.Safe A.plan A.plates.special (D.low X pos d) (D.lifted X pos h r d) →
    A.plan.Exterior A.plates.special (D.low X pos d) (D.lifted X pos h r d) at t

  filter_upwards [t,f.small_rim g] with h a m
  filter_upwards [m] with ν v
  have keep := v.ring.persist (U := D.centers X pos S ν)
    (fun i => (g.continuous i).tendsto.mono_left le) (fun i => tendsto_const_nhds.add
      (tendsto_const_nhds.smul (tendsto_const_nhds.sub
        ((g.continuous (A.plan.base (prev i))).tendsto.mono_left le))))
  filter_upwards [a,g.keeps,keep,g.ready] with d y k e valid
  filter_upwards [y,self_mem_nhdsWithin,(gt_mem_nhds (show (0:ℝ) < 1 from one_pos) :
    ∀ᶠ r : ℝ in 𝓝 0, r < 1).filter_mono le] with r z pr sr
  have lt := v.slots r (le_of_lt pr) sr.le
  have rise := valid.2.1
  refine ⟨v,lt,peak_overlay rise lt valid.1.positive ?_ (v.fan rise lt e)⟩
  exact ⟨e,g.simple,mesh_low k.neat.blocks,
    z ⟨StrictBlocks.oriented k.neat.blocks.1,mesh_low k.neat.blocks,(g.outward lt k).1⟩⟩


end VertexDecision.Cap.Pins.Parameters
