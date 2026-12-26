import VertexDecision.LowStability
import VertexDecision.LowFamily

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Plane Cell Filter _root_.Topology

theorem positive_rat {P : ℝ → Prop} (h : ∀ᶠ d : ℝ in 𝓝[>] 0, P d) :
    ∃ d, 0 < d ∧ ScalarQ d ∧ P d := by
  obtain ⟨r,hr,s⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  obtain ⟨q,a,b⟩ := exists_rat_btwn hr
  exact ⟨q,a,⟨q,rfl⟩,s (show (q:ℝ) ∈ Metric.ball 0 r by
    simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos a] using b) a⟩

def approx (x : ℝ) (j : ℕ) (d : ℝ) : ℝ :=
  if h : x+j*d < x+(j+1)*d then (Classical.choose (exists_rat_btwn h) : ℚ) else x

theorem approx_between {x d : ℝ} {j : ℕ} (p : 0 < d) :
    ScalarQ (approx x j d) ∧ x+j*d < approx x j d ∧ approx x j d < x+(j+1)*d := by
  have h : x+j*d < x+(j+1)*d := by linarith
  rw [approx,dite_eq_left h]
  exact ⟨⟨_,rfl⟩,Classical.choose_spec (exists_rat_btwn h)⟩

theorem approx_tends (x : ℝ) (j : ℕ) : Tendsto (approx x j) (𝓝[>] 0) (𝓝 x) := by
  have h (k : ℝ) : Tendsto (fun d => x+k*d) (𝓝[>] 0) (𝓝 x) := by
    have c : Continuous (fun d : ℝ => x+k*d) := by fun_prop
    simpa using (c.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (h j) (h (j+1))
  · filter_upwards [self_mem_nhdsWithin] with d hd
    exact (approx_between hd).2.1.le
  · filter_upwards [self_mem_nhdsWithin] with d hd
    exact (approx_between hd).2.2.le

theorem approx_strict {x d : ℝ} {j k : ℕ} (h : j < k) (p : 0 < d) :
    approx x j d < approx x k d := by
  have a : (j:ℝ) + 1 ≤ k := by exact_mod_cast h
  exact (approx_between p).2.2.trans_le ((add_le_add_right (mul_le_mul_of_nonneg_right a p.le)
    x).trans (approx_between p).2.1.le)

theorem approx_diff {x y : ℝ} {j k : ℕ} (h : j ≠ k) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, approx x j d ≠ approx y k d := by
  by_cases e : x = y
  · subst y
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact (lt_or_gt_of_ne h).elim (fun t => (approx_strict t hd).ne)
      (fun t => (approx_strict t hd).ne')
  exact ((approx_tends x j).prodMk_nhds (approx_tends y k)).eventually
    (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds e)

theorem rational_approx {I : Type} [Fintype I] (a : I → V2) :
    ∃ f : ℝ → I → V2, (∀ i, Tendsto (fun d => f d i) (𝓝[>] 0) (𝓝 (a i))) ∧
      (∀ d, 0 < d → ∀ i, ScalarQ (f d i).1 ∧ ScalarQ (f d i).2) ∧
      ∀ᶠ d : ℝ in 𝓝[>] 0, Function.Injective (fun i => (f d i).1) := by
  let j (i : I) := (Fintype.equivFin I i).val
  let f (d : ℝ) (i : I) := (approx (a i).1 (j i) d,approx (a i).2 0 d)
  refine ⟨f,fun i => (approx_tends _ _).prodMk_nhds (approx_tends _ _),
    fun d h i => ⟨(approx_between h).1,(approx_between h).1⟩,?_⟩
  refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
  by_cases e : i=k
  · exact Eventually.of_forall fun _ _ => e
  have m : j i ≠ j k := fun u => e ((Fintype.equivFin I).injective (Fin.ext u))
  exact (approx_diff (x := (a i).1) (y := (a k).1) m).mono (fun _ h p => (h p).elim)

end VertexDecision.Cap.Pins
