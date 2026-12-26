import VertexDecision.TenFork

noncomputable section
namespace VertexDecision.Ten.Fork
open Flare

set_option maxHeartbeats 4000000 in
theorem support {d u v z : ℝ} (h : Corners d u v z) (i j : Fin 10)
    (a : i ≠ j) (b : i+1 ≠ j) :
    0 < score d i (vertex d u v z j) := by
  have lo : 0 < d := h.pos
  have hi : d ≤ 1/10000 := h.hi
  have ds : d*d ≤ d/10000 := by linarith only [mul_le_mul_of_nonneg_left hi lo.le]
  have du : 0 ≤ d*u := mul_nonneg lo.le (by linarith only [lo,h.ul])
  have dv : 0 ≤ d*v := mul_nonneg lo.le (by linarith only [lo,h.vl])
  have dz : 0 ≤ d*z := mul_nonneg lo.le (by linarith only [lo,h.zl])
  have zu : d*u ≤ d/1000 := by linarith only [ds,lo,mul_lt_mul_of_pos_left h.uh lo]
  have zv : d*v ≤ d/1000 := by linarith only [ds,lo,mul_lt_mul_of_pos_left h.vh lo]
  have zz : d*z ≤ d/1000 := by linarith only [ds,lo,mul_lt_mul_of_pos_left h.zh lo]
  revert a b
  fin_cases i <;> fin_cases j <;>
    norm_num [score,dot2,plane,vertex,Fin.reduceFinMk,Fin.reduceAdd] <;>
    linarith only [lo,hi,h.ul,h.uh,h.vl,h.vh,h.zl,h.zh,du,dv,dz,zu,zv,zz,ds,sq_nonneg d]

private theorem turn {t : ℝ} {m p q r : V2} (a : dot2 m p+t=0)
    (b : dot2 m q+t=0) (c : 0 < dot2 m r+t) (e : 0 < Plane.det (q-p) m) :
    0 < Plane.det (q-p) (r-p) := by
  have zero : dot2 m (q-p)=0 := by
    simp only [dot2,Prod.fst_sub,Prod.snd_sub] at a b ⊢
    linarith only [a,b]
  have hi : 0 < dot2 m (r-p) := by
    simp only [dot2,Prod.fst_sub,Prod.snd_sub] at a c ⊢
    linarith only [a,c]
  have eq : sq2 m * Plane.det (q-p) (r-p) =
      Plane.det (q-p) m * dot2 m (r-p) + dot2 m (q-p) * Plane.det m (r-p) := by
    simp only [sq2,dot2,Plane.det]
    ring
  rw [zero,zero_mul,add_zero] at eq
  have pos : 0 < sq2 m * Plane.det (q-p) (r-p) := eq.symm ▸ mul_pos e hi
  exact pos_of_mul_pos_right pos (by
    simp only [sq2,dot2]
    nlinarith only [sq_nonneg m.1,sq_nonneg m.2])

theorem ccw {L : ℝ} (big : 10000 ≤ L) (i j : Fin 10) (a : i ≠ j) (b : i+1 ≠ j) :
    0 < Plane.det (tile L (i+1)-tile L i) (tile L j-tile L i) := by
  have h := scaled big
  exact turn (m:=(plane (1/L) i).1) (t:=(plane (1/L) i).2)
    (tight h i).1 (tight h i).2 (support h i j a b) (along h i)

theorem inj {L : ℝ} (big : 10000 ≤ L) : Function.Injective (tile L) := by
  intro i j eq
  by_contra ne
  by_cases e : i+1=j
  · have h := along (scaled big) i
    rw [e] at h
    unfold tile at eq
    rw [eq,sub_self] at h
    norm_num [Plane.det] at h
  have h := ccw big i j ne e
  rw [eq,sub_self] at h
  norm_num [Plane.det] at h

theorem arity {L : ℝ} (big : 10000 ≤ L) : (Set.range (tile L)).ncard = 10 := by
  rw [Set.ncard_range_of_injective (inj big)]
  simp

end VertexDecision.Ten.Fork
