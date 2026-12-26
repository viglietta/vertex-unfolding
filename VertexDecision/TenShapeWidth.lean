import VertexDecision.TenShape

noncomputable section
namespace VertexDecision.Ten.Shape
open Flare

private theorem upper_half {x y : ℝ} (unit : x*x+y*y=1) (hy : 0 ≤ y)
    (lo : -(41/100) ≤ x) (hi : x ≤ 41/100)
    (left : -(49951/25000)*x + 19/8*y ≤ 237/100)
    (right : 0 ≤ x → 19/10*x + 239/100*y ≤ 237/100) : False := by
  have z : y ≤ 1 := by nlinarith only [unit,sq_nonneg x,sq_nonneg (y-1)]
  have k : 1-x*x ≤ y := by nlinarith only [unit,mul_le_mul_of_nonneg_right z hy]
  rcases le_total 0 x with pos|neg
  · linarith only [right pos,k,pos,mul_le_mul_of_nonneg_right hi pos]
  linarith only [left,k,neg,mul_le_mul_of_nonpos_right lo neg]

private theorem U_half {r x y : ℝ} (unit : x*x+y*y=1) (hy : 0 ≤ y)
    (bound : ∀ i j, dot2 (x,y) (U r i - U r j) ≤ 237/100) : False := by
  have l := bound 0 5
  have u := bound 5 0
  have q := bound 3 7
  have d := bound 0 7
  norm_num [dot2,U,point,Udata] at l u q d
  have z : y ≤ 1 := by nlinarith only [unit,sq_nonneg x,sq_nonneg (y-1)]
  refine upper_half unit hy ?_ ?_ ?_ ?_
  · linarith only [l,z]
  · linarith only [u,hy]
  · linarith only [d]
  intro pos
  linarith only [q,pos,hy]

private theorem V_half {r x y : ℝ} (hi : r ≤ 1/20000)
    (unit : x*x+y*y=1) (hy : 0 ≤ y)
    (bound : ∀ i j, dot2 (x,y) (V r i - V r j) ≤ 237/100) : False := by
  have l := bound 0 5
  have u := bound 5 0
  have q := bound 3 6
  have d := bound 0 6
  norm_num [dot2,V,point,Vdata] at l u q d
  have z : y ≤ 1 := by nlinarith only [unit,sq_nonneg x,sq_nonneg (y-1)]
  refine upper_half unit hy ?_ ?_ ?_ ?_
  · linarith only [l,hy]
  · linarith only [u,z]
  · linarith only [d]
  intro pos
  linarith only [q,pos,hy,mul_le_mul_of_nonneg_right hi hy]

theorem U_wide {r : ℝ} {S : Set V2} (keep : ∀ i, U r i ∈ S) :
    ExceedsWidth S (237/100) := by
  intro v h
  by_contra! bad
  rcases le_total 0 v.2 with pos|neg
  · exact U_half (r:=r) h pos (fun i j => bad _ (keep i) _ (keep j))
  refine U_half (r:=r) (x:=-v.1) (y:=-v.2) ?_ (neg_nonneg.mpr neg) ?_
  · simpa only [sq2,dot2,neg_mul_neg] using h
  intro i j
  have k := bad _ (keep j) _ (keep i)
  simp only [dot2,Prod.fst_sub,Prod.snd_sub] at k ⊢
  linarith only [k]

theorem V_wide {r : ℝ} (hi : r ≤ 1/20000) {S : Set V2} (keep : ∀ i, V r i ∈ S) :
    ExceedsWidth S (237/100) := by
  intro v h
  by_contra! bad
  rcases le_total 0 v.2 with pos|neg
  · exact V_half hi h pos (fun i j => bad _ (keep i) _ (keep j))
  refine V_half (x:=-v.1) (y:=-v.2) hi ?_ (neg_nonneg.mpr neg) ?_
  · simpa only [sq2,dot2,neg_mul_neg] using h
  intro i j
  have k := bad _ (keep j) _ (keep i)
  simp only [dot2,Prod.fst_sub,Prod.snd_sub] at k ⊢
  linarith only [k]

end VertexDecision.Ten.Shape
