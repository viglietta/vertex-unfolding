import VertexDecision.Rhombus

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare

def trim (t : ℝ) := t^3*(1-t)

def pendant (t : ℝ) : List V2 :=
  let a := 2*t^2/9
  [(t,-trim t),(1/3,-a),(2/3,-a),E,(2/3+a,1/3+a),(1/3+a,2/3+a),N,
    (-a,2/3),(-a,1/3),(-trim t,t)]

variable {t : ℝ}

theorem pendant_width (t : ℝ) : ExceedsWidth (outline (pendant t)) (7/10) := by
  apply test_width
  intro v unit bad
  have o : 0 ∈ outline (pendant t) := by simp [outline,corners]
  have a : E ∈ outline (pendant t) := by simp [outline,corners,pendant]
  have b : N ∈ outline (pendant t) := by simp [outline,corners,pendant]
  have x : |v.1| ≤ 7/10 := by simpa [E,dot2] using bad _ a _ o
  have y : |v.2| ≤ 7/10 := by simpa [N,dot2] using bad _ b _ o
  have m := sq_le_sq' (abs_le.mp x).1 (abs_le.mp x).2
  have n := sq_le_sq' (abs_le.mp y).1 (abs_le.mp y).2
  unfold sq2 dot2 at unit
  linarith

theorem pendant_tip (pos : 0 < t) (sm : t ≤ 1/100) :
    sq2 (t,-trim t) < (2*t)^2 ∧ sq2 (-trim t,t) < (2*t)^2 := by
  have v : 0 < trim t := mul_pos (by positivity) (by linarith)
  have p : t^2 ≤ t := by nlinarith
  have q : t^3 ≤ t := by nlinarith [mul_le_mul_of_nonneg_left p pos.le]
  have w : trim t ≤ t := by
    unfold trim
    nlinarith [sq_nonneg (t^2)]
  simp only [sq2,dot2]
  constructor <;> nlinarith

set_option maxHeartbeats 2400000 in
theorem pendant_strict_short (p : 0 < t) (h : t ≤ 1/100) :
    Around (GoodSide (outline (pendant t)) (49/100)) 0 (pendant t) := by
  have h2 : t^2 ≤ t/100 := by nlinarith
  have h3 : t^3 ≤ t^2/100 := by nlinarith [mul_le_mul_of_nonneg_right h2 p.le]
  have h4 : t^4 ≤ t^3/100 := by nlinarith [mul_le_mul_of_nonneg_right h3 p.le]
  have p2 : 0 < t^2 := by positivity
  have p3 : 0 < t^3 := by positivity
  have p4 : 0 < t^4 := by positivity
  have z : 0 < trim t := mul_pos p3 (by linarith)
  have large : 2*t^3/3 < trim t := by unfold trim; linarith
  have nz : trim t ≤ t^3 := by unfold trim; linarith
  have a := mul_le_mul_of_nonneg_left h z.le
  have b := mul_le_mul_of_nonneg_left (h2.trans (by linarith : t/100 ≤ 1/100)) z.le
  have c : (trim t)^2 ≤ trim t/100 := by nlinarith
  have d : 0 ≤ t*trim t := by positivity
  have e : 0 ≤ t^2*trim t := by positivity
  have f := sq_nonneg (trim t)
  simp only [Around,Along,pendant,List.cons_append,List.nil_append,and_true,true_or,or_true,
    true_and,GoodSide,StrictSide,outline,cons_all,nil_all]
  repeat' apply And.intro
  all_goals
    first
    | (right; right)
      simp only [det,E,N,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero]
      linarith
    | simp only [sq2,dot2,E,N,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero]
      linarith

end VertexDecision.Lock.Plate
