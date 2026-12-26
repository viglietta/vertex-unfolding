import Flare.Body

noncomputable section
namespace Flare.Stack.Body
open Sections Filter Topology

variable {n : ℕ} (m : Body n)

theorem wall_form (f : Facet n) :
    ∃ l : Form, ∀ p, l.atPt (stretch m.t p) = offset f - dot3 (m.b.wall f) p := by
  obtain ⟨l,h⟩ := (stretch_transports m.ht.ne') (Form.ofDot (-(m.b.wall f)) (offset f))
  exact ⟨l,fun p => by rw [h,Form.eval_dot]; simp [dot3]; ring⟩

theorem wall_test (f : Facet n) :
    ∃ l : Form, (∀ p, m.face (.inl f) p → l.atPt p = 0) ∧
      (∀ g : Facet n, ∀ p, m.face (.inl g) p →
        0 ≤ l.atPt p ∧ (l.atPt p = 0 → m.face (.inl f) p)) ∧
      (∃ p, l.atPt p ≠ 0) ∧
      ∀ v g, ∀ p, m.face (.inl f) p → m.face (.inr (v,g)) p →
        ∃ q, m.face (.inr (v,g)) q ∧ l.atPt q ≠ 0 := by
  obtain ⟨l,h⟩ := m.wall_form f
  refine ⟨l,?_,?_,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    rw [h,m.core_plane f hp,sub_self]
  · rintro g _ ⟨_,⟨v,k,_,rfl⟩,rfl⟩
    rw [h]
    obtain ⟨u,w⟩ := m.b.supports f v (index k)
    refine ⟨sub_nonneg.mpr u, fun eq => ⟨_,⟨v,tip (index k),w.mp (sub_eq_zero.mp eq).symm,?_⟩,rfl⟩⟩
    rw [index_tip]
  · by_contra! z
    have a := (h 0).symm.trans (z _)
    have b := (h (0,0,1)).symm.trans (z _)
    simp [dot3] at a b
    exact vertical f (show (m.b.wall f).2.2 = 0 by linarith)
  · rintro v g _ ⟨p,hp,rfl⟩ hg
    obtain ⟨k,hk,e⟩ := (m.panel_corner _ _).mp hg
    have e1 : m.pos v k = p := (stretch_transports m.ht.ne').injective e
    subst p
    have rimk : rim k := by
      by_contra hc
      exact (m.outside v hc).not_ge (m.core_low f v hp)
    obtain ⟨a,ha,far,hka⟩ := same_ray _ k hk rimk
    refine ⟨stretch m.t (m.pos v a), (m.panel_corner _ _).mpr ⟨a,ha,rfl⟩,?_⟩
    rw [h, ← m.core_plane f hp]
    have d : originAt (m.b.p v) (m.b.r v) (m.b.s v) a =
        originAt (m.b.p v) (m.b.r v) (m.b.s v) k := by rw [← hka,origin_foot]
    have u := mul_ne_zero (advance_pos m.hL a).ne' (((m.good v).1 a far).2.2 f)
    unfold pos Metric.position
    rw [d,dot_add_right,dot_add_right,dot_scale_right,dot_scale_right]
    simp only [Rays.dir,ite_eq_left rimk,ite_eq_right far]
    simp only [show dot3 (m.b.wall f) 0 = 0 by simp [dot3],mul_zero,add_zero,sub_add_cancel_left]
    simpa only [Rays.dir,ite_eq_right far] using neg_ne_zero.mpr u

theorem disk_separate (v w : Vertex n) (h : v ≠ w) (g j : Panel) :
    Separated (m.face (.inr (v,g))) (m.face (.inr (w,j))) := by
  obtain ⟨l,hl⟩ := (stretch_transports m.ht.ne') (Form.ofDot (Rims.sector v w) 0)
  refine ⟨l,?_,?_⟩
  · rintro _ ⟨_,⟨k,_,rfl⟩,rfl⟩
    rw [hl,Form.eval_dot,add_zero]
    exact ⟨(m.inside v w k).le, fun e => ((m.inside v w k).ne' e).elim⟩
  · rintro _ ⟨_,⟨k,_,rfl⟩,rfl⟩
    rw [hl,Form.eval_dot,add_zero]
    exact (m.opp h k).le

theorem mixed (f : Facet n) (v : Vertex n) (g : Panel) :
    Separated (m.face (.inr (v,g))) (m.face (.inl f)) := by
  let score (ε : ℝ) (x : V3) := dot3 (axis v) x - m.b.height +
    ε * (offset f - dot3 (m.b.wall f) x)
  have hs : ∀ᶠ t : ℝ in atTop, ∀ k : Corner, ¬rim k → 0 < score t⁻¹ (m.pos v k) := by
    apply eventually_all.mpr
    intro k
    by_cases h : rim k
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    have a : Continuous fun ε => score ε (m.pos v k) := by unfold score; fun_prop
    have b : 0 < score 0 (m.pos v k) := by simpa [score] using sub_pos.mpr (m.outside v h)
    exact (tendsto_inv_atTop_zero.eventually
      (continuousAt_const.eventually_lt a.continuousAt b)).mono fun _ e _ => e
  obtain ⟨t,ht,hu⟩ := ((eventually_gt_atTop (0:ℝ)).and hs).exists
  obtain ⟨l,hl⟩ := (stretch_transports m.ht.ne')
    (Form.ofDot (axis v - t⁻¹ • m.b.wall f) (t⁻¹ * offset f - m.b.height))
  have test (x : V3) : l.atPt (stretch m.t x) = score t⁻¹ x := by
    rw [hl, Form.eval_dot]
    simp [score,dot3]
    ring
  refine ⟨l,?_,?_⟩
  · rintro _ ⟨_,⟨k,_,rfl⟩,rfl⟩
    rw [test]
    by_cases rimk : rim k
    · unfold score
      rw [m.at_rim v rimk,m.b.level,sub_self,zero_add]
      obtain ⟨he,hh⟩ := m.b.supports f v (index k)
      refine ⟨mul_nonneg (inv_pos.mpr ht).le (sub_nonneg.mpr he),fun e => ?_⟩
      have u := hh.mp (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (inv_pos.mpr ht).ne')).symm
      rw [tip_index _ rimk] at u
      exact ⟨_,⟨v,k,u,rfl⟩,rfl⟩
    exact ⟨(hu k rimk).le,fun e => ((hu k rimk).ne' e).elim⟩
  · rintro _ ⟨p,h,rfl⟩
    rw [test]
    simp only [score,m.core_plane f h,sub_self,mul_zero,add_zero]
    exact sub_nonpos.mpr (m.core_low f v h)

theorem separated (f g : Sheet n) (ne : f ≠ g) :
    Separated (m.face f) (m.face g) ∨ Separated (m.face g) (m.face f) := by
  rcases f with f|⟨v,f⟩ <;> rcases g with g|⟨w,g⟩
  · obtain ⟨l,h,a,_⟩ := m.wall_test f
    exact .inr ⟨l,a g,fun p hp => (h p hp).le⟩
  · exact .inr (m.mixed f w g)
  · exact .inl (m.mixed g v f)
  · by_cases h : v = w
    · subst w
      rw [m.panel,m.panel]
      exact (m.param v).placed_proper (m.frame v) f g (fun e => ne (by rw [e]))
    exact .inl (m.disk_separate v w h f g)

end Flare.Stack.Body
