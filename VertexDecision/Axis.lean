import VertexDecision.Spin
import VertexDecision.Ready
import VertexDecision.Paper

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Tilt Filter _root_.Topology
open scoped Classical

variable {U K R : Type} (A : Pins U K R) (C : R → P2) (n : U → P2) (w : U → ℝ)

def spun (s : ℚ) (x : R) := spin s (C x)

theorem spin_width (s : ℚ) (u : U) (h : ExceedsWidth (A.nominal C u) (w u)) :
    ExceedsWidth (A.nominal (spun C s) u) (w u) := by
  intro v a
  obtain ⟨p,⟨x,e,rfl⟩,q,⟨y,f,rfl⟩,b⟩ := h (spin (-(s:ℝ)) v) (by rwa [spin_norm])
  refine ⟨_,⟨x,e,rfl⟩,_,⟨y,f,rfl⟩,?_⟩
  rwa [spun,spun,spin_cast,spin_cast,← spin_dot]

variable [Fintype K]

def chartAt (s : ℝ) (b : A.Bottom) :=
  let rot (x : R) := spin s (real2 (C x))
  onPaper A.graph (fun k => rot (A.pin (.inl k))) (fun k => rot (A.pin (.inr k)))
    (real2 ∘ n) 0 (A.owner b.val) (rot b.val)

theorem chart_real (s : ℚ) : A.chartAt C n s = A.view (spun C s) n 0 := by
  funext b
  simp [chartAt,view,firstAt,secondAt,Function.comp_def,spun]

theorem chart_begin : A.chartAt C n 0 = A.view C n 0 := by
  funext b
  simp [chartAt,view,firstAt,secondAt,Function.comp_def]

theorem chart_cont (b : A.Bottom) : Continuous (fun s => A.chartAt C n s b) := by
  let m (u : U) (x : R) (s : ℝ) := Tilt.plan 0 (real2 (n u)) (spin s (real2 (C x)))
  have f (u : U) (x : R) : Continuous (m u x) := by
    have h := spin_cont (real2 (C x))
    simp only [m,Tilt.start,shear]
    fun_prop
  let l (k : K) := real2 (C (A.pin (.inl k)))
  let r (k : K) := real2 (C (A.pin (.inr k)))
  have g : Continuous (fun s => layout A.graph (spin s ∘ l) (spin s ∘ r) (real2 ∘ n)
      0 (A.owner b.val) (spin s (real2 (C b.val)))) := by
    unfold layout Links.place Links.displacement
    apply (f _ _).add
    apply continuous_finsetSum
    intro i _
    by_cases h : A.graph.side i (A.owner b.val)
    · simp only [ite_eq_left h]
      exact continuous_const
    · simp only [ite_eq_right h]
      exact (f _ _).sub (f _ _)
  exact g.fst.prodMk g.snd.fst

theorem side_ne (h : A.Ready C n w) (x : R) :
    real2 (C x) ≠ real2 (C (A.along x)) := by
  have e := ((A.stays (A.along x)).trans (A.stays x)).symm
  have a := h.draw.side x _ e (A.long x) (A.plates.next_ne (A.along x))
  rw [A.initial_turn C n x _ e] at a
  intro b
  simp [Cell.turn,b,Plane.det] at a

theorem choose_axis [Fintype U] [Fintype R] (h : A.Ready C n w) :
    ∃ q : ℚ, 0 < q ∧ ∀ s : ℚ, 0 < s → s ≤ q →
      A.UprightFamily (A.view (spun C s) n) (A.solid (spun C s) n) scale w ∧
      ∀ d, A.congruent (real2 ∘ C) (A.solid (spun C s) n d) := by
  let p (x : R) (s : ℝ) := (spin s (real2 (C x))).1
  let test (_ : Unit) (s : ℝ) := A.Drawing (A.chartAt C n s) ∧
    (∀ x, 0 < s → p x s ≠ p (A.along x) s) ∧
    (∀ x u, A.touches x u → |p x s - p (A.along x) s| < w u)
  have good : ∀ i, ∀ᶠ s in 𝓝 (0:ℝ), test i s := by
    intro _
    refine (A.keep_drawing (A.chart_cont C n) (by rw [A.chart_begin]; exact h.draw)).and
      ((eventually_all.mpr fun x => spin_general (A.side_ne C n w h x)).and ?_)
    apply eventually_all.mpr
    intro x
    apply eventually_all.mpr
    intro u
    by_cases e : A.touches x u
    · have ct : Continuous (fun s => |p x s - p (A.along x) s|) :=
        ((spin_cont _).fst.sub (spin_cont _).fst).abs
      have a : |p x 0 - p (A.along x) 0| < w u := by simpa [p] using h.span x u e
      filter_upwards [ct.continuousAt.eventually (gt_mem_nhds a)] with s hs
      exact fun _ => hs
    · exact Eventually.of_forall fun _ a => (e a).elim
  obtain ⟨q,a,b⟩ := Cell.rational_threshold test good
  refine ⟨q,a,?_⟩
  intro s h₁ h₂
  have hs : (0:ℝ) < s := by exact_mod_cast h₁
  obtain ⟨draw,ne,span⟩ := b s hs.le (by exact_mod_cast h₂) ()
  rw [A.chart_real] at draw
  refine ⟨A.ready_family _ _ _ ⟨draw,fun u =>
    ⟨(h.wide u).1,A.spin_width C w s u (h.wide u).2⟩,?_⟩ ?_,?_⟩
  · intro x u e
    simpa only [spun,spin_cast] using span x u e
  · intro x
    simpa only [spun,spin_cast] using ne x hs
  · intro d x y e
    rw [A.solid_distance _ _ _ _ _ e,spun,spun,spin_cast,spin_cast,spin_isometry]
    rfl

end VertexDecision.Cap.Pins
