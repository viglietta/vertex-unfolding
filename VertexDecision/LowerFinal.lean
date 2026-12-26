import VertexDecision.LowerProjection

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Slice Yard WallLine Filter _root_.Topology
open Plates hiding ground low
open scoped Classical

variable {U K R : Type} {A : Pins U K R} (D : A.Parameters)
variable (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
variable [Fintype R]

def ratesOn (v : Belt R) := D.rate (A.plates.mark.symm v)

def yard (h r d : ℝ) :=
  A.placed (X d) (pos d) (D.low X pos d) D.H D.ratesOn h r

variable {D X pos} {δ : ℝ → ℝ} {w : U → ℝ} {ε h r d : ℝ}
variable (g : D.Built X pos δ w ε)
include g

theorem Built.correct (k : D.Aligned X pos ε d) (v : Belt R) :
    A.correct (X d) (pos d) (D.low X pos d) D.H D.ratesOn v := by
  obtain ⟨j,rfl⟩ := A.plates.mark.surjective v
  have r := (g.rising k).1
  have m := r.mount j
  have p := r.inward j
  have q := r.out j
  have e : A.foundation.floor (A.plan.succ j) =
      A.plates.ground (A.plates.march (A.plates.mark j)) :=
    congrArg A.plates.ground (A.plates.marked j)
  unfold planFoot planZ at m q
  rw [e] at m q
  simp only [Pins.correct,ratesOn,Equiv.symm_apply_apply]
  exact ⟨m,p,q⟩

theorem Built.continuous_yard (h r : ℝ) (x : A.Yard) :
    ContinuousAt (fun d => D.yard X pos h r d x) 0 := by
  rcases x with b|v|⟨v,b,i⟩
  · exact g.family.chart b
  · exact g.continuous v
  · exact fitted_cont (g.continuous v) (g.continuous (A.plates.march v))
      (g.family.chart _) (g.family.spatial _).snd.snd (g.correct g.limit v).1.positive
      (g.correct g.limit v).1.belowA (slotPoint b i (D.ratesOn v) h r)

variable [Fintype U]

theorem Built.steady :
    ∀ᶠ h : ℝ in 𝓝 0, ∀ᶠ r : ℝ in 𝓝 0, ∀ᶠ d : ℝ in 𝓝 0,
      A.Safe (D.yard X pos h r d) := by
  have m : ∀ᶠ h : ℝ in 𝓝 0, A.Safe (D.yard X pos h 0 0) := by
    apply g.safe.keep
    rintro (b|v|⟨v,b,i⟩)
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · let C := A.fence (X 0) (pos 0) (D.low X pos 0) D.H v
      have k := C.slot_limit b i (D.ratesOn v) 0
      cases b <;> exact k
  filter_upwards [m] with h a
  have n : ∀ᶠ r : ℝ in 𝓝 0, A.Safe (D.yard X pos h r 0) := by
    apply a.keep
    intro x
    change ContinuousAt (fun r => D.yard X pos h r 0 x) 0
    rcases x with b|v|⟨v,b,i⟩
    · exact continuousAt_const
    · exact continuousAt_const
    · let C := A.fence (X 0) (pos 0) (D.low X pos 0) D.H v
      change ContinuousAt (fun r => C.plan (slotPoint b i (D.ratesOn v) h r)) 0
      unfold Frame.plan slotPoint bend bulge
      fun_prop
  filter_upwards [n] with r a
  exact a.keep (g.continuous_yard h r)

theorem Built.cluster :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ d : ℝ in 𝓝[>] 0,
      A.Cluster (D.yard X pos h r d) := by
  have le : 𝓝[>] (0:ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  filter_upwards [g.steady.filter_mono le,g.small] with h a k
  filter_upwards [a.filter_mono le,self_mem_nhdsWithin,
    (gt_mem_nhds (show (0:ℝ) < 1 from one_pos) : ∀ᶠ r : ℝ in 𝓝 0, r < 1).filter_mono le]
      with r b p q
  change 0 < r at p
  filter_upwards [b.filter_mono le,g.keeps,g.family.valid] with d e m u
  have y : ∀ v, Small (D.ratesOn v) h r := fun v => k r p.le q.le _
  exact (rails u.toDrawing m.neat (g.correct m) y p e).assemble e.1.remote

theorem Built.projections :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ f j, Meet (D.yard X pos h r d) (A.region f) (A.region j) :=
  g.cluster.mono fun _ p => p.mono fun _ q => q.mono fun _ t => t.meet

end VertexDecision.Cap.Pins.Parameters
