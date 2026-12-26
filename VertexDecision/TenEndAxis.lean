import VertexDecision.TenEndLength

noncomputable section
namespace VertexDecision.Ten.End
open Flare Filter _root_.Topology

variable {m : ℕ} [NeZero m] {g : Fin m → V2} {w : Fin m → ℝ}

theorem Strict.injective (s : Strict g) : Function.Injective g := by
  rw [← Set.injOn_univ]
  refine Set.injOn_of_ncard_image_eq ?_
  rw [Set.image_univ,s.size]
  simp

def axis (t : ℝ) := -Narrow.axis t

theorem axis_cast (q : ℚ) :
    axis q = (((8*q/(16+q^2):ℚ) : ℝ), (((16-q^2)/(16+q^2):ℚ) : ℝ)) := by
  apply Prod.ext <;> simp only [axis,Narrow.axis,Prod.fst_neg,Prod.snd_neg] <;> push_cast <;> ring

theorem axis_unit (t : ℝ) : sq2 (axis t) = 1 := by
  simpa only [axis,sq2,dot2,Prod.fst_neg,Prod.snd_neg,neg_mul_neg] using Narrow.axis_length t

def score (p : V2) (t : ℝ) := dot2 (axis t) p

theorem score_zero (p : V2) : score p 0 = p.2 := by norm_num [score,dot2,axis,Narrow.axis]

theorem score_cont (p : V2) : Continuous (score p) := by
  unfold score axis Narrow.axis dot2
  simp only [Prod.fst_neg,Prod.snd_neg]
  fun_prop (disch := intro t; positivity)

theorem score_ne {p z : V2} (e : p ≠ z) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → score p t ≠ score z t := by
  by_cases eq : p.2 = z.2
  · refine Eventually.of_forall fun t pos h => e (Prod.ext ?_ eq)
    have nz : (axis t).1 ≠ 0 := by
      simp only [axis,Narrow.axis,Prod.fst_neg,neg_ne_zero]
      exact div_ne_zero (by nlinarith) (by positivity)
    simp only [score,dot2,eq,add_left_inj] at h
    exact mul_left_cancel₀ nz h
  have c := ((score_cont p).sub (score_cont z)).continuousAt (x := 0)
  have h := c.eventually_ne (by simpa only [score_zero] using sub_ne_zero.mpr eq :
    score p 0 - score z 0 ≠ 0)
  exact h.mono fun _ u _ => sub_ne_zero.mp u

structure GoodAxis (g : Fin m → V2) (w : Fin m → ℝ) (t : ℝ) : Prop where
  unit : sq2 (axis t) = 1
  distinct : Function.Injective (fun i => score (g i) t)
  order : ∀ i j, (g i).2 < (g j).2 → score (g i) t < score (g j) t
  span : ∀ i, |score (g i) t-score (g (i+1)) t| < w i

theorem choose_axis (s : Strict g) (bounds : ∀ i, |(g i).2-(g (i+1)).2| < w i) :
    ∃ q : ℚ, 0 < q ∧ ∀ t : ℝ, 0 < t → t ≤ q → GoodAxis g w t := by
  have distinct : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i j, i ≠ j → 0 < t → score (g i) t ≠ score (g j) t := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i=j
    · exact Eventually.of_forall fun _ ne => (ne h).elim
    exact (score_ne (s.injective.ne h)).mono fun _ b _ => b
  have order : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i j, (g i).2 < (g j).2 → score (g i) t < score (g j) t := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : (g i).2 < (g j).2
    · have c := ((score_cont (g i)).sub (score_cont (g j))).continuousAt (x := 0)
      have b : score (g i) 0 - score (g j) 0 < 0 := by
        simpa only [score_zero] using sub_neg.mpr h
      exact (c.eventually (gt_mem_nhds b)).mono fun _ e _ => sub_neg.mp e
    exact Eventually.of_forall fun _ lt => (h lt).elim
  have small : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, |score (g i) t-score (g (i+1)) t| < w i := by
    refine eventually_all.mpr fun i => ?_
    have c := ((score_cont (g i)).sub (score_cont (g (i+1)))).abs.continuousAt (x := 0)
    have b : |score (g i) 0 - score (g (i+1)) 0| < w i := by
      simpa only [score_zero] using bounds i
    exact c.eventually (gt_mem_nhds b)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (distinct.and (order.and small))
  obtain ⟨q,lo,hi⟩ := exists_rat_btwn hr
  refine ⟨q,by exact_mod_cast lo,?_⟩
  intro t p b
  have mem : t ∈ Metric.ball (0:ℝ) r := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos p] using b.trans_lt hi
  obtain ⟨d,o,e⟩ := sub mem
  refine ⟨axis_unit _,?_,o,e⟩
  intro i j eq
  exact of_not_not fun ne => d i j ne p eq

theorem Spans.axis (h : Spans g w) (s : Strict g) :
    ∃ q : ℚ, 0 < q ∧ ∀ t : ℝ, 0 < t → t ≤ q →
      GoodAxis g w t ∧ ∀ i, i ≠ 2 → score (g 2) t < score (g i) t := by
  obtain ⟨q,p,b⟩ := choose_axis (w := w) s (fun i => (h i).2)
  exact ⟨q,p,fun t x y => ⟨b t x y,fun i e => (b t x y).order 2 i ((h i).1 e)⟩⟩

end VertexDecision.Ten.End
