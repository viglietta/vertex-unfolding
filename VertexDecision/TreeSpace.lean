import VertexDecision.TreeDrawing

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Filter Tilt _root_.Topology
open scoped Classical

variable {U K R : Type} {A : Pins U K R} {C : R → P2}
    {P : A.Ancestry} {w : U → ℝ}

structure Prototype (P : A.Ancestry) (C : R → P2) (w : U → ℝ) : Prop where
  faces : A.ConvexRows (real2 ∘ C)
  incoming : P.Forward (real2 ∘ C)
  width : ∀ u, 0 < w u ∧ ExceedsWidth (A.nominal C u) (w u)
  span : ∀ x u, A.touches x u → |(real2 (C x)).1-(real2 (C (A.along x))).1| < w u

theorem spin_turn (s : ℝ) (x y z : V2) :
    Cell.turn (spin s x) (spin s y) (spin s z) = Cell.turn x y z := by
  have k : (cosine s)^2+(scale s)^2 = 1 := by
    simpa [spin,sq2,dot2,←sq] using spin_norm s (1,0)
  simp only [Cell.turn,Plane.det,spin,Prod.fst_sub,Prod.snd_sub]
  linear_combination ((y.1-x.1)*(z.2-x.2)-(y.2-x.2)*(z.1-x.1))*k

theorem ConvexRows.injective {Y : R → V2} (h : A.ConvexRows Y)
    (x y : R) (e : A.owner x = A.owner y) (d : x ≠ y) : Y x ≠ Y y := by
  have a : Y x ≠ Y (A.along x) := by
    have t := h x (A.along (A.along x)) (by rw [A.stays,A.stays]) (A.long x)
      (A.plates.next_ne (A.along x))
    intro g
    rw [Cell.turn,g,sub_self] at t
    simp [Plane.det] at t
  intro g
  have k := h x y e d.symm (fun f => a (f ▸ g))
  rw [Cell.turn,g,sub_self] at k
  simp [Plane.det] at k

theorem Prototype.generic [Fintype R] [Fintype U] (h : Prototype P C w) :
    ∃ q : ℚ, 0 < q ∧ ∀ s : ℚ, 0 < s → s ≤ q →
      Prototype P (spun C s) w ∧ A.DistinctX (real2 ∘ spun C s) := by
  let x (i : R) (s : ℝ) := (spin s (real2 (C i))).1
  have cont (i : R) : Continuous (x i) := (spin_cont _).fst
  let test (_ : Unit) (s : ℝ) :=
    (∀ i j, A.owner i = A.owner j → i ≠ j → 0 < s → x i s ≠ x j s) ∧
    (∀ v, v ≠ P.root → ∀ i, A.owner i = v → i ≠ P.entry v → x (P.entry v) s < x i s) ∧
    (∀ i u, A.touches i u → |x i s - x (A.along i) s| < w u)
  have g : ∀ t, ∀ᶠ s in 𝓝 (0:ℝ), test t s := by
    intro _
    refine Eventually.and ?_ (Eventually.and ?_ ?_)
    · apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro j
      by_cases a : A.owner i = A.owner j ∧ i ≠ j
      · exact (spin_general (h.faces.injective i j a.1 a.2)).mono fun _ k _ _ => k
      · exact Eventually.of_forall fun _ e d => (a ⟨e,d⟩).elim
    · apply eventually_all.mpr
      intro v
      by_cases e : v = P.root
      · exact Eventually.of_forall fun _ a => (a e).elim
      suffices t : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i, A.owner i = v → i ≠ P.entry v →
          x (P.entry v) s < x i s from t.mono fun _ k _ => k
      apply eventually_all.mpr
      intro i
      by_cases d : A.owner i = v ∧ i ≠ P.entry v
      · have a : x (P.entry v) 0 < x i 0 := by simpa [x] using h.incoming v e i d.1 d.2
        have z := ((cont i).sub (cont (P.entry v))).continuousAt.eventually (lt_mem_nhds (sub_pos.mpr a))
        exact z.mono fun _ k _ _ => sub_pos.mp k
      · exact Eventually.of_forall fun _ a b => (d ⟨a,b⟩).elim
    · apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro u
      by_cases e : A.touches i u
      · have a : |x i 0 - x (A.along i) 0| < w u := by simpa [x] using h.span i u e
        have z := ((cont i).sub (cont (A.along i))).abs.continuousAt.eventually (gt_mem_nhds a)
        exact z.mono fun _ k _ => k
      · exact Eventually.of_forall fun _ a => (e a).elim
  obtain ⟨q,pos,work⟩ := Cell.rational_threshold test g
  refine ⟨q,pos,?_⟩
  intro s lo hi
  have a : (0:ℝ) < s := by exact_mod_cast lo
  obtain ⟨d,f,b⟩ := work _ a.le (by exact_mod_cast hi) ()
  refine ⟨⟨?_,?_,fun u => ⟨(h.width u).1,A.spin_width C w s u (h.width u).2⟩,?_⟩,?_⟩
  · intro i j e l r
    simpa only [Function.comp_apply,spun,spin_cast,spin_turn] using h.faces i j e l r
  · intro v e i p z
    simpa only [Function.comp_apply,spun,spin_cast] using f v e i p z
  · intro i u e
    simpa only [spun,spin_cast] using b i u e
  · intro i j e l
    simpa only [Function.comp_apply,spun,spin_cast] using d i j e l a

theorem Prototype.space [Fintype R] [Fintype U] [Fintype K] (h : Prototype P C w) :
    ∃ (q : ℚ) (n : U → P2),
      A.UprightFamily (A.view (spun C q) n) (A.solid (spun C q) n) scale w ∧
      ∀ d, A.congruent (real2 ∘ C) (A.solid (spun C q) n d) := by
  obtain ⟨q,pos,small⟩ := h.generic
  obtain ⟨t,g⟩ := small q pos le_rfl
  obtain ⟨n,u⟩ := draw_tree t.faces g t.incoming
  refine ⟨q,n,A.ready_family _ _ _ ⟨u,t.width,t.span⟩ (fun i =>
    g i _ (A.stays i).symm (A.plates.next_ne i).symm),?_⟩
  intro d x y e
  rw [A.solid_distance _ _ _ _ _ e,spun,spun,spin_cast,spin_cast,spin_isometry]
  rfl

end VertexDecision.Cap.Pins
