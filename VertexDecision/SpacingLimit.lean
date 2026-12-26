import VertexDecision.RimLimit
import VertexDecision.RimOrder

noncomputable section
namespace VertexDecision.DiskSection
open Flare Separation Filter _root_.Topology

variable {D F J : Type} [Fintype D] {u : D → Fin 3 → V3}
    {θ H M : ℝ} {μ : Filter J}

def tiltRows (θ : ℝ) (u : D → Fin 3 → V3) (i : D) (j : Fin 3) : V3 :=
  let p := u i j
  (p.1,θ*p.1+p.2.1,p.2.2)

structure Reference (M H θ : ℝ) (u : D → Fin 3 → V3) : Prop where
  big : 10000 ≤ M
  transverse : 120*M*slots D*|θ| ≤ 1
  high : ∀ i j, (u i j).2.2 = H
  shape : ∀ i, RimLimit.Slender M (slots D) (u i)
  sorted : RowOrder (tiltRows θ u)

def numbering (θ : ℝ) (u : D → Fin 3 → V3) := rank (tiltRows θ u)

theorem slots_one (D : Type) [Fintype D] : 1 ≤ slots D := by
  unfold slots
  exact le_add_of_nonneg_left (by positivity)

theorem Reference.spacing (a : Reference M H θ u) (v : J → D → Fin 3 → V3)
    (c : ∀ i j, Tendsto (fun x => v x i j) μ (𝓝 (u i j))) :
    ∀ᶠ x in μ, ∀ walls : F → V3 → Prop,
      (∀ f i, Screen M {p | walls f p} (Set.range (v x i))) →
      Spacing M (slots D) walls (v x) (numbering θ u) := by
  have a₁ : ∀ᶠ x in μ, ∀ i, Ready M (slots D) (v x i) (RimLimit.gradient (v x i)) := by
    refine eventually_all.mpr fun i => ?_
    exact (a.shape i).ready (by linarith [a.big]) (by linarith [slots_one D]) (a.high i)
      (fun x => v x i) (c i)
  have a₂ := a.sorted.retained (H := H) a.high (fun x => tiltRows θ (v x)) (by
    intro i j
    have t := c i j
    exact Tendsto.prodMk_nhds t.fst_nhds (Tendsto.prodMk_nhds
      ((t.fst_nhds.const_mul θ).add t.snd_nhds.fst_nhds) t.snd_nhds.snd_nhds))
  filter_upwards [a₁,a₂] with x m n walls s
  refine ⟨a.big,slots_one _,rank_index _,a.sorted.ranked,fun i => ⟨_,m i⟩,s,?_⟩
  intro i j h
  refine ⟨θ,a.transverse,fun k l => ?_⟩
  simpa only [driftPlane,divider,Flare.Sections.Form.atPt,tiltRows,numbering,
    zero_mul,one_mul,zero_add] using n i j h k l

end VertexDecision.DiskSection
