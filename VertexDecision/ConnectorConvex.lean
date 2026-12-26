import VertexDecision.Connector

noncomputable section
namespace VertexDecision.Ten.Connector
open Flare
variable {L r q : ℝ}

set_option maxHeartbeats 6800000 in
theorem Fit.all_sides (h : Fit L r q) : Shape.Clockwise (plate L r q) := by
  have lp : 0 ≤ L := by linarith only [h.big]
  have ll := mul_le_mul_of_nonneg_right h.big lp
  have ra := mul_le_mul_of_nonneg_right h.lo.le lp
  have qa := mul_le_mul_of_nonneg_right h.lo'.le lp
  have rb := mul_le_mul_of_nonneg_right h.hi.le lp
  have qb := mul_le_mul_of_nonneg_right h.hi'.le lp
  intro i j e f
  fin_cases i <;> fin_cases j
  all_goals try exact (f (by decide)).elim
  all_goals try exact (e (by decide)).elim
  all_goals norm_num [plate,Plane.det]
  all_goals linarith only [h.big,h.lo,h.lo',h.hi,h.hi',h.p,h.u,h.p',h.u',ll,ra,rb,qa,qb]

theorem Fit.injective (h : Fit L r q) : Function.Injective (plate L r q) := by
  intro i j eq
  by_contra diff
  have test (x y : Fin 10) (ne : x ≠ y) (same : plate L r q x = plate L r q y) :
      x+1 = y := by
    by_contra bad
    have k := h.all_sides x y ne bad
    rw [← same,sub_self] at k
    simp [Plane.det] at k
  exact (by decide : ∀ i j : Fin 10, i+1=j → j+1=i → False)
    i j (test _ _ diff eq) (test _ _ (Ne.symm diff) eq.symm)

theorem Fit.arity (h : Fit L r q) : (Set.range (plate L r q)).ncard = 10 := by
  rw [Set.ncard_range_of_injective h.injective]
  simp

theorem Fit.extreme (h : Fit L r q) : Shape.Extreme (Set.range (plate L r q)) :=
  Shape.extreme h.all_sides (by decide)

end VertexDecision.Ten.Connector
