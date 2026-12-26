import VertexDecision.LateBend
import VertexDecision.FoldedChoice

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Filter _root_.Topology
open scoped Classical

variable {U K R : Type} {A : Pins U K R} [Fintype R] {D : A.Parameters}
variable {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
variable {δ : ℝ → ℝ} {w : U → ℝ} {ε h r d : ℝ}

variable {ρ : ℝ} (g : D.Built X pos δ w ε)
include g

omit [Fintype R] in
theorem Built.broader (leρ : ε ≤ ρ) : A.Neat (X 0) (D.low X pos 0) ρ := by
  have k := g.limit.neat
  exact ⟨k.blocks,k.around,k.trim,fun j =>
    (k.near j).trans_le (pow_le_pow_left₀ g.positive.le leρ 2)⟩

omit [Fintype R] in
theorem Built.freeWidth (slack : A.slack (X 0) w ρ) (leρ : ε ≤ ρ)
    {j : Option A.WallIndex} {u : U} (a : A.adjacent (A.plates.mark j) u) :
    0 < w u - 6*ρ := by
  have t := (g.broader leρ).width (g.positive.trans_le leρ) slack a
  exact sub_pos.mpr ((le_add_of_nonneg_left (abs_nonneg _)).trans_lt t)

variable [Fintype U]

theorem Built.spaced_zero (slack : A.slack (X 0) w ρ) (leρ : ε ≤ ρ) : D.Fits X pos δ w ρ 0 0 0 := by
  intro j u a b i c k
  let C := D.frame X pos 0 j
  have m : sq3 (realize (δ 0) D.H C.p - realize (δ 0) D.H C.q) < (w u-6*ρ)^2 :=
    ((g.broader leρ).metric (g.positive.trans_le leρ) slack
      (by simpa only [g.family.limit] using g.family.varies.tendsto)
      (tendsto_const_nhds (x := D.H)) g.continuous).self_of_nhds (A.plates.mark j) u a
  have n : sq3 (realize (δ 0) D.H C.q - realize (δ 0) D.H C.p) < (w u-6*ρ)^2 := by
    rw [← neg_sub]
    simpa only [sq3,dot3,Prod.fst_neg,Prod.snd_neg,neg_mul_neg] using m
  have e : (0:ℝ) < (w u-6*ρ)^2 := pow_pos (g.freeWidth slack leρ a) _
  change sq3 (C.position _ (slotPoint b i _ _ _) - C.position _ (slotPoint c k _ _ _)) < _
  cases b <;> cases c <;>
    simp only [initial,Frame.position,Bool.false_eq_true,ite_false,ite_true,Frame.home,Frame.away,
      sub_zero,sub_self] <;> first | exact m | exact n | simpa [sq3,dot3] using e


theorem Built.readySpacing (slack : A.slack (X 0) w ρ) (leρ : ε ≤ ρ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
      D.Fits X pos δ w ρ h r d := by
  have le : 𝓝[>] (0:ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have a : ∀ᶠ h : ℝ in 𝓝 0, D.Fits X pos δ w ρ h 0 0 := by
    refine Fits.keep (f := id) (k := fun _ => 0) (l := fun _ => 0) (g.spaced_zero slack leρ) ?_
    intro j b i
    have t := smooth b i (D.rate j) 0
    unfold post Frame.position Frame.plan realize
    fun_prop
  filter_upwards [a.filter_mono le] with h m
  have v : ∀ᶠ d : ℝ in 𝓝 0, D.Fits X pos δ w ρ h 0 d :=
    Fits.keep (f := fun _ => h) (k := fun _ => 0) (l := id) m (g.cont_post h 0)
  filter_upwards [v.filter_mono le] with d n
  refine (Fits.keep (f := fun _ => h) (k := id) (l := fun _ => d) n ?_).filter_mono le
  intro j b i
  unfold post Frame.position Frame.plan realize slotPoint bend bulge
  fun_prop


end VertexDecision.Cap.Pins.Parameters
