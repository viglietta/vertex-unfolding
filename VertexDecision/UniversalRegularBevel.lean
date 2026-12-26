import VertexDecision.UniversalRegularStrip

noncomputable section
namespace VertexDecision.Universal.Regular
open Flare
open Lock.Plate (StrictSide Perimeter Trail Along)
set_option maxHeartbeats 1200000

variable {δ : ℝ} {a b c e : Option Bool} {x y z : V2}

theorem longEdge (i : band x) (j : band y) (d : x.1 + 3/40 ≤ y.1)
    (l : -7/8 ≤ z.1) (r : z.1 ≤ 7/8) (v : -9/40 ≤ z.2) :
    0 < Lock.det (y-x) (z-x) := by
  obtain ⟨i1,i2,i3,i4⟩ := i
  obtain ⟨j1,j2,j3,j4⟩ := j
  have t := mul_le_mul (show (3:ℝ)/40 ≤ y.1-x.1 by linarith)
    (show (3:ℝ)/5 ≤ z.2-x.2 by linarith) (by norm_num) (by linarith)
  have b := mul_le_mul (show |y.2-x.2| ≤ 1/1000 by rw [abs_le]; constructor <;> linarith)
    (show |z.1-x.1| ≤ 2 by rw [abs_le]; constructor <;> linarith) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at b
  simp only [Lock.det,Prod.fst_sub,Prod.snd_sub]
  linarith only [t,(abs_le.mp b).2]

theorem bevel (i : band x) (j : band y) (h : 0 ≤ x.1) (k : y.1 ≤ 0)
    (c : (z.1 + 3/40 ≤ x.1 ∧ -7/8 ≤ z.2) ∨
         (y.1 + 3/40 ≤ z.2 ∧ z.1 ≤ 7/8) ∨
         (z.1 ≤ 9/40 ∧ 874/1000 ≤ z.2) ∨
         (z.1 ≤ -874/1000 ∧ -9/40 ≤ z.2)) :
    0 < Lock.det (turn y-x) (z-x) := by
  obtain ⟨i1,i2,i3,i4⟩ := i
  obtain ⟨j1,j2,j3,j4⟩ := j
  let u := -y.2-x.1
  let v := y.1-x.2
  have g : 3/5 < u := by unfold u; linarith
  have f : 3/5 < v := by unfold v; linarith
  have t : u ≤ 1 := by unfold u; linarith
  have r : v ≤ 1 := by unfold v; linarith
  change 0 < u*(z.2-x.2)-v*(z.1-x.1)
  rcases c with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · linarith only [f,t,mul_le_mul_of_nonneg_left (show -(1/1000) ≤ z.2 - x.2 by linarith)
      (by linarith : 0 ≤ u),mul_le_mul_of_nonneg_left (show z.1-x.1 ≤ -(3/40) by linarith)
        (by linarith : 0 ≤ v)]
  · have l := mul_le_mul_of_nonneg_left (show 3/40 ≤ z.2-y.1 by linarith) (by linarith : 0 ≤ u)
    have o := mul_le_mul_of_nonneg_left (show z.1+y.2 ≤ 1/1000 by linarith) (by linarith : 0 ≤ v)
    rw [show u*(z.2-x.2)-v*(z.1-x.1) = u*(z.2-y.1)-v*(z.1+y.2) by unfold u v; ring]
    linarith only [l,o,g,r]
  · linarith only [g,r,mul_le_mul_of_nonneg_left (show 1 ≤ z.2-x.2 by linarith)
      (by linarith : 0 ≤ u),mul_le_mul_of_nonneg_left (show z.1-x.1 ≤ 1/4 by linarith)
      (by linarith : 0 ≤ v)]
  exact sub_pos.mpr (lt_of_lt_of_le (mul_neg_of_pos_of_neg (by linarith : 0 < v)
    (by linarith : z.1-x.1 < 0)) (mul_nonneg (by linarith) (by linarith)))

end VertexDecision.Universal.Regular
