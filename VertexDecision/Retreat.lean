import VertexDecision.RetreatTurn

noncomputable section
namespace VertexDecision.Retreat
open Flare Branches Filter Topology

theorem elbow_continuous {u v : V2} (p : 0 < sq2 (u+v)) :
    ContinuousAt (elbow u v) (u+v) := by
  have d : Continuous (disc u v) := by unfold disc shadow sq2 dot2; fun_prop
  have s : Continuous (side u v) := by
    unfold side
    by_cases h : Plane.det (u+v) u < 0
    · simp only [h,ite_true]; fun_prop
    simp only [h,ite_false]; fun_prop
  have e : Continuous (shadow u v) := by unfold shadow sq2 dot2; fun_prop
  have f : Continuous sq2 := by unfold sq2 dot2; fun_prop
  unfold elbow
  fun_prop (disch := exact p.ne')

def moved (a b c : Turn) (u v x : V2) :=
  a.act u + a.act (b.act v) + a.act (b.act (c.act x))

theorem free_end {u v : V2} (h : Plane.det u v ≠ 0) {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ w in 𝓝 (u+v), ∃ a b c, near δ a ∧ near δ b ∧ near δ c ∧
      ∀ x : V2, moved a b c u v x = w+x := by
  obtain ⟨hu,hv,hw,hd⟩ := near_centers h
  have p : Continuous sq2 := by unfold sq2 dot2; fun_prop
  have q : Continuous (disc u v) := by unfold disc shadow sq2 dot2; fun_prop
  have f := elbow_continuous hw
  have g : ContinuousAt (fun z => z - elbow u v z) (u+v) := continuousAt_id.sub f
  have l := aiming hu d f (elbow_center hw)
  have r := aiming hv d g (by rw [elbow_center hw,add_sub_cancel_left])
  filter_upwards [p.continuousAt.eventually (lt_mem_nhds hw),
    q.continuousAt.eventually (lt_mem_nhds hd),l,r] with w hp hq front back
  obtain ⟨u',v'⟩ := circles hp (le_of_lt hq)
  obtain ⟨a,au,ac,as'⟩ := seek hu u'
  obtain ⟨b,bv,bc,bs⟩ := seek hv v'
  rw [← ac,← as'] at front
  rw [← bc,← bs] at back
  refine ⟨a,rel a b,undo b,⟨by linarith only [front.1],by linarith only [front.2,d]⟩,
    rel_small front.1 back.1 front.2 back.2,⟨?_,?_⟩,?_⟩
  · change 99/100 ≤ b.c; linarith only [back.1]
  · change |-b.s| < δ; rw [abs_neg]; linarith only [back.2,d]
  intro x
  rw [moved,rel_action,rel_action,undo_action,au,bv,add_sub_cancel]

theorem translate {u v : V2} (h : Plane.det u v ≠ 0) {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ t in 𝓝 (0 : V2), ∃ a b c, near δ a ∧ near δ b ∧ near δ c ∧
      ∀ x : V2, moved a b c u v x = u+v+x+t := by
  have e : Tendsto (fun t => u+v+t) (𝓝 (0:V2)) (𝓝 (u+v)) := by
    have f : Continuous (fun t : V2 => u+v+t) := by fun_prop
    simpa only [add_zero] using f.tendsto 0
  filter_upwards [e.eventually (free_end h d)] with t a
  obtain ⟨p,q,r,i,j,k,l⟩ := a
  exact ⟨p,q,r,i,j,k,fun x => (l x).trans (add_right_comm _ _ _)⟩

end VertexDecision.Retreat
