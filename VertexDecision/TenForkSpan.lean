import VertexDecision.TenForkTurns

noncomputable section
namespace VertexDecision.Ten.Fork
open Flare

theorem width {L : ℝ} {S : Set V2} (keep : ∀ i, tile L i ∈ S) :
    ExceedsWidth S (15/2) := by
  intro v h
  by_contra! bad
  have a := bad _ (keep 5) _ (keep 8)
  have b := bad _ (keep 8) _ (keep 5)
  have c := bad _ (keep 5) _ (keep 2)
  have e := bad _ (keep 2) _ (keep 5)
  have f := bad _ (keep 2) _ (keep 8)
  have g := bad _ (keep 8) _ (keep 2)
  norm_num [dot2,tile,vertex] at a b c e f g
  have x : v.1*v.1 ≤ 1849/10000 := by
    nlinarith only [mul_nonneg (show 0 ≤ 43/100-v.1 by linarith only [a])
      (show 0 ≤ 43/100+v.1 by linarith only [b])]
  have y : v.2*v.2 ≤ 7396/10000 := by
    nlinarith only [mul_nonneg (show 0 ≤ 86/100-v.2 by linarith only [c,g])
      (show 0 ≤ 86/100+v.2 by linarith only [f,e])]
  unfold sq2 dot2 at h
  linarith only [x,y,h]

def limit (i : Fin 10) : ℝ :=
  if i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5 ∨ i = 7 ∨ i = 8 then 23/10 else 73/10

theorem limit_pos (i : Fin 10) : 0 < limit i ∧ limit i ≤ 73/10 := by
  unfold limit
  split <;> norm_num

set_option maxHeartbeats 1300000 in
theorem vertical {d u v z : ℝ} (h : Corners d u v z) (i : Fin 10) :
    (i ≠ 2 → (vertex d u v z 2).2 < (vertex d u v z i).2) ∧
    |(vertex d u v z i).2 - (vertex d u v z (i+1)).2| < limit i := by
  fin_cases i <;> norm_num [vertex,limit,Fin.reduceFinMk,Fin.reduceAdd,abs_lt,abs_of_pos h.pos] <;>
    repeat' first | constructor | linarith only [h.pos,h.hi,h.ul,h.uh,h.zl,h.zh]

theorem span {L : ℝ} (big : 10000 ≤ L) (i : Fin 10) :
    (i ≠ 2 → (tile L 2).2 < (tile L i).2) ∧
    |(tile L i).2 - (tile L (i+1)).2| < limit i :=
  vertical (scaled big) i

end VertexDecision.Ten.Fork
