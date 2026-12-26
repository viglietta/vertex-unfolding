import VertexDecision.ReceiverPin

noncomputable section
namespace VertexDecision.Ten
open Flare Branches

def flank (u e x : ℝ) : V2 := (x,e-u*x)

def Outside (L D u e : ℝ) (z : V2) : Prop :=
  ∃ n : V2, n ≠ 0 ∧
    dot2 n (flank u e (-D-L/8)) ≤ dot2 n z ∧
    dot2 n (flank u e (-D+L/8)) ≤ dot2 n z ∧
    dot2 n (0,2*L) ≤ dot2 n z

theorem Outside.low {L D u e : ℝ} {z : V2}
    (outside : Outside L D u e z) (big : 10000 ≤ L)
    (pos : L ≤ D) (cap : D ≤ 2*L) (off : e ≤ 0)
    (whereX : |z.1+D| ≤ 16) (top : z.2+u*z.1-e ≤ 24) :
    z.2 + u*z.1 - e ≤ 0 := by
  obtain ⟨⟨a,b⟩,nz,h,k,t⟩ := outside
  by_contra! bad
  let v := a-b*u
  let w := z.2+u*z.1-e
  simp only [dot2,flank] at h k t
  have le : -(z.1+D+L/8)*v ≤ w*b := by unfold w v; linarith only [h]
  have ge : (L/8-(z.1+D))*v ≤ w*b := by unfold w v; linarith only [k]
  have peak : (2*L-e)*b ≤ z.1*v+w*b := by unfold w v; linarith only [t]
  rw [abs_le] at whereX
  have x : L/10 ≤ z.1+D+L/8 := by linarith only [whereX.1,big]
  have y : L/10 ≤ L/8-(z.1+D) := by linarith only [whereX.2,big]
  have r : L*|v| ≤ 10*w*b := by
    rcases le_total 0 v with p|p
    · rw [abs_of_nonneg p]
      linarith only [ge,mul_le_mul_of_nonneg_right y p]
    rw [abs_of_nonpos p]
    linarith only [le,mul_le_mul_of_nonpos_right x p]
  have lp : 0 < L := by linarith
  have wp : 0 < w := bad
  have bp : 0 < b := by
    by_contra! h0
    have b0 : b = 0 := by
      have m := (mul_nonneg lp.le (abs_nonneg v)).trans r
      exact le_antisymm h0 (nonneg_of_mul_nonneg_right m (by positivity))
    rw [b0,mul_zero] at r
    have v0 := abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right r lp)
    exact nz (Prod.ext (show a = 0 by simpa [v,b0] using v0) b0)
  have bound : |z.1| ≤ 3*L := by rw [abs_le]; constructor <;> linarith
  have comp := mul_le_mul_of_nonneg_right bound (abs_nonneg v)
  rw [← abs_mul] at comp
  have wb : w*b ≤ 24*b := mul_le_mul_of_nonneg_right top bp.le
  linarith only [peak,(le_abs_self _).trans comp,r,wb,bp,
    mul_le_mul_of_nonneg_right big bp.le,mul_nonpos_of_nonpos_of_nonneg off bp.le]

end VertexDecision.Ten
