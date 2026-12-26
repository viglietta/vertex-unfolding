import VertexDecision.PlatePlane
import VertexDecision.LowFamily

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Tilt Filter _root_.Topology
open scoped Classical

variable {U K R : Type} (A : Pins U K R) (C : R → P2) (n : U → P2) (w : U → ℝ)
  [Fintype K]

def touches (x : R) (u : U) :=
  A.plates.uses u (A.point x) ∨ A.plates.uses u (A.point (A.along x))

structure Ready : Prop where
  draw : A.Drawing (A.view C n 0)
  wide : ∀ u, 0 < w u ∧ ExceedsWidth (A.nominal C u) (w u)
  span : ∀ x u, A.touches x u →
    |(real2 (C x)).1 - (real2 (C (A.along x))).1| < w u

def shadow (d : ℝ) (x : R) := Separation.xy (A.solid C n d (A.point x))

theorem shadow_continuous (x : R) : Continuous (fun d : ℝ => A.shadow C n d x) := by
  have a := A.view_continuous C n (A.point x)
  have g : Continuous (fun d : ℝ => scale d) := by
    unfold scale
    fun_prop (disch := intro d; positivity)
  exact a.fst.prodMk (g.mul a.snd)

theorem shadow_zero (x : R) :
    sq2 (A.shadow C n 0 x - A.shadow C n 0 (A.along x)) =
      ((real2 (C x)).1 - (real2 (C (A.along x))).1)^2 := by
  have h := congrArg Prod.fst (A.initial_difference C n x (A.along x) (A.stays x).symm)
  have e (y : R) : A.shadow C n 0 y = ((A.site (A.view C n 0) y).1,0) := by
    change Cell.flatten (scale (0:ℝ)) (A.site (A.view C n 0) y) = _
    simp [Cell.flatten,scale]
  rw [e,e]
  simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,← sq]
  exact congrArg (fun t : ℝ => t^2) h

theorem short_eventually [Fintype U] [Fintype R] (h : A.Ready C n w) :
    ∀ᶠ d in 𝓝 (0:ℝ), ∀ x u, A.touches x u →
      sq2 (A.shadow C n d x - A.shadow C n d (A.along x)) < (w u)^2 := by
  apply eventually_all.mpr
  intro x
  apply eventually_all.mpr
  intro u
  by_cases e : A.touches x u
  · have g : Continuous (fun d => sq2 (A.shadow C n d x - A.shadow C n d (A.along x))) := by
      have f := A.shadow_continuous C n
      unfold sq2 dot2
      fun_prop
    have t : sq2 (A.shadow C n 0 x - A.shadow C n 0 (A.along x)) < (w u)^2 := by
      rw [A.shadow_zero,← sq_abs]
      exact pow_lt_pow_left₀ (h.span x u e) (abs_nonneg _) (by decide)
    filter_upwards [g.continuousAt.eventually (gt_mem_nhds t)] with d hd
    exact fun _ => hd
  · exact Eventually.of_forall fun _ a => (e a).elim

theorem side_span (x : R) :
    (A.site (A.view C n 0) x).1 - (A.site (A.view C n 0) (A.along x)).1 =
    (real2 (C x)).1 - (real2 (C (A.along x))).1 :=
  congrArg Prod.fst (A.initial_difference C n x (A.along x) (A.stays x).symm)

theorem ready_family [Fintype U] [Fintype R] (h : A.Ready C n w)
    (hz : ∀ x, (real2 (C x)).1 ≠ (real2 (C (A.along x))).1) :
    A.UprightFamily (A.view C n) (A.solid C n) scale w := by
  have g : Continuous (fun d : ℝ => scale d) := by
    unfold scale
    fun_prop (disch := intro d; positivity)
  refine ⟨h.draw,fun b => (A.view_continuous C n b).continuousAt,?_,g.continuousAt,
    by simp [scale],?_,?_,?_,?_⟩
  · intro b
    have a := continuous_layout A.graph (real2 ∘ A.firstAt C) (real2 ∘ A.secondAt C)
      (real2 ∘ n) (A.owner b.val) (real2 (C b.val))
    exact (a.fst.prodMk ((g.mul a.snd.fst).prodMk a.snd.snd)).continuousAt
  · intro x
    rw [← sub_ne_zero,A.side_span]
    exact sub_ne_zero.mpr (hz x)
  · intro x u e
    rw [A.side_span]
    exact h.span x u e
  · have draw := A.keep_drawing (A.view_continuous C n) h.draw
    have short := A.short_eventually C n w h
    filter_upwards [draw.filter_mono nhdsWithin_le_nhds,
      short.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with d a b hd
    exact ⟨a,Tilt.pos hd,fun _ => ⟨rfl,rfl⟩,A.solid_flat C n d,
      fun u => ⟨(h.wide u).1,A.solid_width C n d u h.draw (h.wide u).2⟩,b⟩
  · apply Eventually.of_forall
    rintro _ ⟨q,rfl⟩
    exact A.exact_solid C n q

end VertexDecision.Cap.Pins
