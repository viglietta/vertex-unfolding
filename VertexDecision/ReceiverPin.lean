import VertexDecision.TenJoint

noncomputable section
namespace VertexDecision.Ten
open Flare Branches
open WeakPrecision (cos_le)

variable {L : ℝ} {t : Turn}

def MainPin (L : ℝ) (t : Turn) : Prop :=
  ∃ (p q : ℝ) (n : V2), 0 < p ∧ p ≤ 2 ∧ 0 < q ∧ q ≤ 2 ∧ n ≠ 0 ∧
    dot2 n (-2*L,-p) ≤ 0 ∧ dot2 n (L,-q) ≤ 0 ∧
    0 ≤ dot2 n (t.act (-L,11/20)) ∧ 0 ≤ dot2 n (t.act (L,11/20))

theorem MainPin.coarse (big : 10000 ≤ L) (pin : MainPin L t) :
    99/100 ≤ t.c ∧ |L*t.s| ≤ 4 := by
  obtain ⟨p,q,⟨x,y⟩,pp,hp,pq,hq,nz,h,k,a,b⟩ := pin
  simp only [dot2,Turn.act] at h k a b
  have lp : 0 < L := by linarith only [big]
  have yp : 0 < y := by
    by_contra! bad
    have xy : L*x = 0 := by
      nlinarith only [h,k,mul_nonpos_of_nonneg_of_nonpos pp.le bad,
        mul_nonpos_of_nonneg_of_nonpos pq.le bad]
    have ex := (mul_eq_zero.mp xy).resolve_left lp.ne'
    have ey : y = 0 := by nlinarith only [h,xy,pp,bad]
    exact nz (Prod.ext ex ey)
  have bx : |L*x| ≤ 2*y := by
    rw [abs_le]
    constructor <;> nlinarith only [h,k,yp,mul_le_mul_of_nonneg_right hp yp.le,
      mul_le_mul_of_nonneg_right hq yp.le]
  have sx : |x| ≤ y/1000 := by
    rw [abs_mul,abs_of_pos lp] at bx
    nlinarith only [bx,big,abs_nonneg x,yp]
  have cs : |t.c| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith only [t.unit,sq_nonneg t.s]
  have ss : |t.s| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith only [t.unit,sq_nonneg t.c]
  have m := mul_le_mul sx ss (abs_nonneg _) (by positivity)
  rw [← abs_mul,mul_one,abs_le] at m
  have n := mul_le_mul bx cs (abs_nonneg _) (by positivity)
  rw [← abs_mul,mul_one,abs_le] at n
  have up := mul_le_mul_of_nonneg_left (cos_le t) yp.le
  have small : |L*t.s| ≤ 4 := by
    rw [abs_le]
    constructor <;> apply le_of_mul_le_mul_left _ yp <;>
      linarith only [m.1,m.2,n.1,n.2,up,a,b,yp]
  have tiny : |t.s| ≤ 1/100 := by
    rw [abs_mul,abs_of_pos lp] at small
    nlinarith only [big,small,abs_nonneg t.s]
  have co : -(1/1000) ≤ t.c := by
    apply le_of_mul_le_mul_left _ yp
    linarith only [a,b,m.1]
  refine ⟨?_,small⟩
  rw [abs_le] at tiny
  nlinarith only [co,t.unit,tiny.1,tiny.2]

end VertexDecision.Ten
