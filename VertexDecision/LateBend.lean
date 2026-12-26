import VertexDecision.LowerLabels

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Filter _root_.Topology
open scoped Classical

variable {U K R : Type} {A : Pins U K R} [Fintype R] {D : A.Parameters}
variable {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
variable {δ : ℝ → ℝ} {w : U → ℝ} {ε h r d : ℝ}

variable (g : D.Built X pos δ w ε)
include g

theorem Built.readySafe (e : ε ≤ 1/16) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ j,
      WallLine.Safe (D.frame X pos d j) (δ d) (D.rate j) h r ε := by
  have le : 𝓝[>] (0:ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have small : ∀ᶠ d : ℝ in 𝓝 0, δ d < 1 :=
    g.family.varies.eventually (gt_mem_nhds (by rw [g.family.limit]; norm_num))
  filter_upwards [g.bit.filter_mono le,g.small] with h b c
  filter_upwards [g.keeps,g.family.valid,small.filter_mono le] with d k u v
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds (show (0:ℝ) < 1 from one_pos) : ∀ᶠ r : ℝ in 𝓝 0, r < 1).filter_mono le] with r p q j
  exact ⟨u.positive,v.le,g.positive,e,(g.rising k).2 j,k.speeds j,c r (le_of_lt p) q.le j,b j d⟩

variable [Fintype U]

theorem Built.readyFits :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
      D.Fits X pos δ w ε h r d := by
  have le : 𝓝[>] (0:ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have a : ∀ᶠ h : ℝ in 𝓝 0, D.Fits X pos δ w ε h 0 0 := by
    refine Fits.keep (f := id) (k := fun _ => 0) (l := fun _ => 0) g.fits_zero ?_
    intro j b i
    have t := smooth b i (D.rate j) 0
    unfold post Frame.position Frame.plan realize
    fun_prop
  filter_upwards [a.filter_mono le] with h m
  have v : ∀ᶠ d : ℝ in 𝓝 0, D.Fits X pos δ w ε h 0 d :=
    Fits.keep (f := fun _ => h) (k := fun _ => 0) (l := id) m (g.cont_post h 0)
  filter_upwards [v.filter_mono le] with d n
  refine (Fits.keep (f := fun _ => h) (k := id) (l := fun _ => d) n ?_).filter_mono le
  intro j b i
  unfold post Frame.position Frame.plan realize slotPoint bend bulge
  fun_prop

theorem Built.readyCluster :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
      A.Cluster (D.yard X pos h r d) := by
  have le : 𝓝[>] (0:ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  filter_upwards [g.steady.filter_mono le,g.small] with h a k
  have n := a.self_of_nhds
  filter_upwards [n.filter_mono le,g.keeps,g.family.valid] with d e m u
  have b : ∀ᶠ r : ℝ in 𝓝 0, A.Safe (D.yard X pos h r d) := by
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
  filter_upwards [b.filter_mono le,self_mem_nhdsWithin,
    (gt_mem_nhds (show (0:ℝ) < 1 from one_pos) : ∀ᶠ r : ℝ in 𝓝 0, r < 1).filter_mono le]
      with r a' p q
  change 0 < r at p
  have y : ∀ v, Small (D.ratesOn v) h r := fun v => k r p.le q.le _
  exact (rails u.toDrawing m.neat (g.correct m) y p a').assemble a'.1.remote

end VertexDecision.Cap.Pins.Parameters
