import VertexDecision.DistanceElimination

noncomputable section
namespace VertexDecision.RealSystem.Distance

def threshold (n m : ℕ) : ℝ := (1/2:ℝ)^(2^budget (n+2) m)

theorem threshold_pos (n m : ℕ) : 0 < threshold n m := by
  unfold threshold
  positivity

theorem threshold_le (n m : ℕ) : threshold n m ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

variable {V : Type} [Fintype V] {G : List (Gate V)} {w : V → ℝ}

theorem gap (compact : ∃ B, ∀ x, sumSquares G x ≤ 1 → Bounded x B)
    (near : sumSquares G w < threshold (Fintype.card V) G.length) :
    ∃ y, Solves G y := by
  classical
  obtain ⟨B,inside⟩ := compact
  have wb := inside w (near.le.trans (threshold_le _ _))
  obtain ⟨y,_,small⟩ := (compact_box B).exists_isMinOn ⟨w,wb⟩ (squares_continuous G).continuousOn
  refine ⟨y,squares_zero.mp ?_⟩
  by_contra nonzero
  have yp : 0 < sumSquares G y :=
    lt_of_le_of_ne (squares_nonneg _ _) (Ne.symm nonzero)
  let ε := threshold (Fintype.card V) G.length
  let C := 1 + (sumSquares G y)⁻¹
  have cp : 1 ≤ C := le_add_of_nonneg_right (inv_nonneg.mpr yp.le)
  obtain ⟨t,large,top,tp⟩ :=
    ((Filter.eventually_ge_atTop (6*C^(degree V + 1))).and
      ((Filter.eventually_gt_atTop (moment w/(ε-sumSquares G w))).and
       (Filter.eventually_gt_atTop (0:ℝ)))).exists
  obtain ⟨x,mini⟩ := min_on_box G tp w
  have best : sumSquares G x < ε := by
    have e := mini w
    unfold energy at e
    apply lt_of_mul_lt_mul_left _ tp.le
    linarith only [e,(div_lt_iff₀ (sub_pos.mpr near)).mp top,moment_nonneg x]
  have low : sumSquares G y ≤ sumSquares G x :=
    small (inside _ (best.le.trans (threshold_le _ _)))
  have xp := yp.trans_le low
  have critical : Critical G x (t/6) := by
    intro i
    linarith only [stationary mini i]
  have prior : |(sumSquares G x)⁻¹| ≤ C := by
    rw [abs_of_pos (inv_pos.mpr xp)]
    exact (inv_anti₀ yp low).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨c,nz,lim,e⟩ := inv_annihilator G
  have estimate := eval2_sharp (degree V) c (cost G) C nz
    (fun p => by exact_mod_cast lim p) cp (t/6) (by linarith only [large])
    _ prior (e x _ critical xp)
  have b := estimate.trans (cost_bound G)
  rw [abs_of_pos (inv_pos.mpr xp)] at b
  exact best.not_ge (by
    change threshold (Fintype.card V) G.length ≤ sumSquares G x
    rw [threshold,one_div,inv_pow]
    exact (inv_le_comm₀ (by positivity) xp).mpr b)

end VertexDecision.RealSystem.Distance
