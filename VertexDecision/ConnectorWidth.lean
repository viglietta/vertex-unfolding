import VertexDecision.Connector

noncomputable section
namespace VertexDecision.Ten.Connector
open Flare
variable {L r q : ℝ}

private theorem unit_test {x y : ℝ} (big : 40000 ≤ L) (unit : x*x+y*y=1)
    (a : 5/2*L*|y| ≤ 5/2*L-1)
    (b : 3*L*|x| + (5/2*L-4)*|y| ≤ 5/2*L-1) : False := by
  have lp : 0 ≤ L := by linarith
  have xs := abs_nonneg x
  have ys := abs_nonneg y
  have high : |y| ≤ 1 := by nlinarith only [unit,sq_abs y,sq_nonneg x]
  have co : 1 ≤ |x|+|y| := by
    nlinarith only [unit,sq_abs x,sq_abs y,xs,ys,mul_nonneg xs ys]
  have sm : L*|x| ≤ 6 := by
    linarith only [b,high,mul_le_mul_of_nonneg_left co lp]
  have tiny : |x| ≤ 1/100 := by linarith only [sm,mul_le_mul_of_nonneg_right big xs]
  have d : 1 ≤ |y|+|x| * |x| := by nlinarith only [unit,sq_abs x,sq_abs y,ys,high]
  have h := mul_le_mul_of_nonneg_right sm xs
  linarith only [a,tiny,h,mul_le_mul_of_nonneg_left d lp]

theorem Fit.width (h : Fit L r q) {S : Set V2} (keep : ∀ i, plate L r q i ∈ S) :
    ExceedsWidth S (5/2*L-1) := by
  rintro ⟨x,y⟩ unit
  change x*x+y*y = 1 at unit
  by_contra! bad
  have a := bad _ (keep 2) _ (keep 7)
  have b := bad _ (keep 7) _ (keep 2)
  have u := bad _ (keep 1) _ (keep 6)
  have v := bad _ (keep 3) _ (keep 8)
  have w := bad _ (keep 6) _ (keep 1)
  have z := bad _ (keep 8) _ (keep 3)
  norm_num [plate,dot2] at a b u v w z
  apply unit_test h.big unit
  · rcases le_total 0 y with g|g
    · rw [abs_of_nonneg g]; linarith only [a]
    rw [abs_of_nonpos g]; linarith only [b]
  have t := mul_le_mul_of_nonneg_right (add_le_add h.hi.le h.hi'.le) (abs_nonneg y)
  rcases le_total 0 x with i|i <;> rcases le_total 0 y with j|j <;>
    first | rw [abs_of_nonneg i] | rw [abs_of_nonpos i]
  all_goals first | rw [abs_of_nonneg j] at t ⊢ | rw [abs_of_nonpos j] at t ⊢
  all_goals linarith only [t,u,v,w,z]

end VertexDecision.Ten.Connector
