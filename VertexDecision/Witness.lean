import VertexDecision.Eliminate
import VertexDecision.Minimize
import VertexDecision.Exponent

noncomputable section
namespace VertexDecision.RealSystem
open Filter

variable {V : Type} [Fintype V]

theorem small_witness {G : List (Gate V)} {w : V → ℝ} (sol : Solves G w) :
    ∃ x, Solves G x ∧ Bounded x ((2:ℝ)^(2^budget (Fintype.card V) G.length)) := by
  classical
  apply bounded_solution sol
  let C := moment w+1
  have hc : 1 ≤ C := le_add_of_nonneg_left (moment_nonneg _)
  filter_upwards [eventually_ge_atTop (6*C^(degreeBound V + 1)),eventually_gt_atTop (0:ℝ)]
    with t large tp
  obtain ⟨x,h⟩ := minimum_exists sol tp
  have prior : Bounded x C := by
    have top := h w
    unfold energy at top
    rw [squares_zero.mpr sol,mul_zero,add_zero] at top
    intro i
    unfold C
    linarith [coordinate_le x i,mul_nonneg tp.le (squares_nonneg G x)]
  have cr : Critical G x (t/6) := by
    intro i
    linarith only [stationary h i]
  have estimate := critical_bound G C hc prior (by linarith : C^(degreeBound V+1) ≤ t/6) cr
  exact ⟨x,h,fun i => (estimate i).trans (height_bound (Fintype.card V) G.length)⟩

theorem bounded_iff (G : List (Gate V)) :
    (∃ x, Solves G x) ↔
    ∃ x, Solves G x ∧ Bounded x ((2:ℝ)^(2^budget (Fintype.card V) G.length)) :=
  ⟨by rintro ⟨x,h⟩; exact small_witness h,by rintro ⟨x,h,_⟩; exact ⟨x,h⟩⟩

end VertexDecision.RealSystem
