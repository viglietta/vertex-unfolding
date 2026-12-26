import VertexDecision.TiltPlane

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Filter _root_.Topology
open scoped Classical

variable {U K R : Type} (A : Pins U K R) [Fintype U] [Fintype R]
variable {X : ℝ → A.Bottom → V2}

def splitAt (u v : U) (Y : A.Bottom → V2) :=
  ∃ n : V2, ∃ c : ℝ,
    (∀ b, A.plates.uses u b → 0 ≤ dot2 n (Y b) - c ∧
      (dot2 n (Y b) = c → A.plates.uses v b)) ∧
    (∀ b, A.plates.uses v b → dot2 n (Y b) - c ≤ 0 ∧
      (dot2 n (Y b) = c → A.plates.uses u b))

variable {A}

omit [Fintype U] [Fintype R] in
theorem split_center {u v : U} (ne : u ≠ v) (hc : ∀ p, Continuous (fun d => X d p))
    {n : V2} {b : ℝ}
    (eq : ∀ p, A.plates.uses u p → A.plates.uses v p → dot2 n (X 0 p) = b) :
    ∃ c : ℝ → ℝ, Continuous c ∧ c 0 = b ∧
      ∀ p, A.plates.uses u p → A.plates.uses v p → ∀ d, dot2 n (X d p) = c d := by
  by_cases shared : ∃ a, A.plates.uses u a ∧ A.plates.uses v a
  · obtain ⟨a,h,g⟩ := shared
    refine ⟨fun d => dot2 n (X d a),?_,eq a h g,?_⟩
    · unfold dot2
      fun_prop
    · intro p r t d
      rw [A.plates.proper u v p a ne r t h g]
  · exact ⟨fun _ => b,continuous_const,rfl,fun p r t => (shared ⟨p,r,t⟩).elim⟩

omit [Fintype U] in
theorem keep_separator (hc : ∀ p, Continuous (fun d => X d p))
    (h : A.Drawing (X 0)) {u v : U} (ne : u ≠ v) :
    ∀ᶠ d in 𝓝 (0:ℝ), A.splitAt u v (X d) := by
  obtain ⟨n,b,left,right⟩ := h.separate u v ne
  have eq (p) (a : A.plates.uses u p) (k : A.plates.uses v p) : dot2 n (X 0 p) = b :=
    le_antisymm (sub_nonpos.mp (right p k).1) (sub_nonneg.mp (left p a).1)
  obtain ⟨c,ct,at0,move⟩ := split_center ne hc eq
  have diff (p) : Continuous (fun d => dot2 n (X d p) - c d) := by
    unfold dot2
    fun_prop
  have l : ∀ᶠ d in 𝓝 (0:ℝ), ∀ p, A.plates.uses u p →
      0 ≤ dot2 n (X d p)-c d ∧ (dot2 n (X d p)=c d → A.plates.uses v p) := by
    apply eventually_all.mpr
    intro p
    by_cases a : A.plates.uses u p
    · by_cases k : A.plates.uses v p
      · exact Eventually.of_forall fun d _ => ⟨by rw [move p a k d,sub_self],fun _ => k⟩
      have pos : 0 < dot2 n (X 0 p)-c 0 := by
        rw [at0]
        exact sub_pos.mpr (lt_of_le_of_ne (sub_nonneg.mp (left p a).1)
          (fun z => k ((left p a).2 z.symm)))
      filter_upwards [(diff p).continuousAt.eventually (lt_mem_nhds pos)] with d g
      exact fun _ => ⟨g.le,fun z => ((sub_pos.mp g).ne z.symm).elim⟩
    · exact Eventually.of_forall fun _ z => (a z).elim
  have r : ∀ᶠ d in 𝓝 (0:ℝ), ∀ p, A.plates.uses v p →
      dot2 n (X d p)-c d ≤ 0 ∧ (dot2 n (X d p)=c d → A.plates.uses u p) := by
    apply eventually_all.mpr
    intro p
    by_cases a : A.plates.uses v p
    · by_cases k : A.plates.uses u p
      · exact Eventually.of_forall fun d _ => ⟨by rw [move p k a d,sub_self],fun _ => k⟩
      have neg : dot2 n (X 0 p)-c 0 < 0 := by
        rw [at0]
        exact sub_neg.mpr (lt_of_le_of_ne (sub_nonpos.mp (right p a).1)
          (fun z => k ((right p a).2 z)))
      filter_upwards [(diff p).continuousAt.eventually (gt_mem_nhds neg)] with d g
      exact fun _ => ⟨g.le,fun z => ((sub_neg.mp g).ne z).elim⟩
    · exact Eventually.of_forall fun _ z => (a z).elim
  filter_upwards [l,r] with d a k
  exact ⟨n,c d,a,k⟩

theorem keep_drawing (hc : ∀ p, Continuous (fun d => X d p))
    (h : A.Drawing (X 0)) : ∀ᶠ d in 𝓝 (0:ℝ), A.Drawing (X d) := by
  have side : ∀ᶠ d in 𝓝 (0:ℝ), ∀ x y, A.owner x = A.owner y → y ≠ x → y ≠ A.along x →
      0 < Cell.turn (A.site (X d) x) (A.site (X d) (A.along x)) (A.site (X d) y) := by
    apply eventually_all.mpr
    intro x
    apply eventually_all.mpr
    intro y
    by_cases z : A.owner x = A.owner y ∧ y ≠ x ∧ y ≠ A.along x
    · have ct : Continuous (fun d =>
          Cell.turn (A.site (X d) x) (A.site (X d) (A.along x)) (A.site (X d) y)) := by
        unfold site Cell.turn Plane.det
        fun_prop
      filter_upwards [ct.continuousAt.eventually (lt_mem_nhds (h.side x y z.1 z.2.1 z.2.2))]
        with d k
      exact fun _ _ _ => k
    · exact Eventually.of_forall fun _ a b c => (z ⟨a,b,c⟩).elim
  have split : ∀ᶠ d in 𝓝 (0:ℝ), ∀ u v, u ≠ v → A.splitAt u v (X d) := by
    apply eventually_all.mpr
    intro u
    apply eventually_all.mpr
    intro v
    by_cases ne : u ≠ v
    · exact (keep_separator hc h ne).mono fun _ e _ => e
    · exact Eventually.of_forall fun _ f => (ne f).elim
  filter_upwards [side,split] with d a b
  exact ⟨a,b⟩

end VertexDecision.Cap.Pins
