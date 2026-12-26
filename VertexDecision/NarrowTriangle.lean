import VertexDecision.Narrow

noncomputable section
namespace VertexDecision.Narrow
open Flare Branches
open WeakPrecision (cos_le)

def d : V2 := (-24951/25000,-1/40)
def w : V2 := (-26926/25000,-2)

def Separated (z : V2) : Prop :=
  ∃ n : V2, n ≠ 0 ∧ 0 ≤ dot2 n z ∧ dot2 n d ≤ dot2 n z ∧ dot2 n w ≤ dot2 n z

theorem bounds {a b : Turn} (ha : Small a) (hb : Small b) :
    (tip a b).1 ≤ -97/100 ∧ -(3/10) ≤ (tip a b).2 ∧ (tip a b).2 ≤ -6/100 := by
  have u : 0 ≤ a.c := by linarith only [ha.1]
  have v : 0 ≤ b.c := by linarith only [hb.1]
  have c1 := mul_le_mul ha.1 hb.1 (by norm_num) u
  have c2 := mul_le_mul (cos_le a) (cos_le b) v zero_le_one
  have s1 := mul_nonneg ha.2.1 hb.2.1
  have s2 := mul_le_mul ha.2.2 hb.2.2 hb.2.1 (by norm_num)
  have x1 := mul_nonneg ha.2.1 v
  have x2 := mul_le_mul ha.2.2 (cos_le b) v (by norm_num)
  have y1 := mul_le_mul_of_nonneg_right ha.1 hb.2.1
  have y2 := mul_le_mul_of_nonneg_right (cos_le a) hb.2.1
  simp only [tip,Turn.act,Prod.fst_sub,Prod.snd_sub]
  refine ⟨?_,?_,?_⟩ <;>
    linarith only [c1,c2,s1,s2,x1,x2,y1,y2,hb.1,hb.2.1,hb.2.2,cos_le b]

theorem separation_height {z : V2} (x : z.1 ≤ -97/100)
    (lo : -(3/10) ≤ z.2) (hi : z.2 ≤ -6/100) (sep : Separated z) : height z ≤ 0 := by
  obtain ⟨n,h,u,v,t⟩ := sep
  by_contra! bad
  unfold height at bad
  let r := -2*z.1 + 26926/25000*z.2
  let s := z.1/40 - 24951/25000*z.2
  let k : ℝ := 1969154/1000000
  have rp : 0 < r := by unfold r; linarith only [x,lo]
  have sp : 0 < s := by unfold s; linarith only [bad,hi]
  have kp : 0 < k-r-s := by unfold k r s; linarith only [bad]
  have balance : r * dot2 n d + s * dot2 n w = k * dot2 n z := by
    simp only [r,s,k,d,w,dot2]
    ring
  have a := mul_le_mul_of_nonneg_left v rp.le
  have b := mul_le_mul_of_nonneg_left t sp.le
  have zero : dot2 n z = 0 := by
    by_contra a0
    have p := mul_pos kp (lt_of_le_of_ne u (Ne.symm a0))
    linarith only [p,a,b,balance]
  rw [zero] at v t balance
  have vd : dot2 n d = 0 := by
    by_contra g
    linarith only [mul_neg_of_pos_of_neg rp (lt_of_le_of_ne v g),
      mul_nonpos_of_nonneg_of_nonpos sp.le t,balance]
  have tw : dot2 n w = 0 := by
    by_contra g
    rw [vd] at balance
    linarith only [mul_neg_of_pos_of_neg sp (lt_of_le_of_ne t g),balance]
  simp only [d,w,dot2] at vd tw
  exact h (Prod.ext (by change n.1 = 0; linarith only [vd,tw])
    (by change n.2 = 0; linarith only [vd,tw]))

theorem geometric_row {a : ℕ → Turn} {n : ℕ} (ha : ∀ i, i ≤ n → Small (a i))
    (sep : ∀ i, i < n → Separated (tip (a i) (a (i+1)))) : Row a n := by
  refine ⟨ha,fun i hi => ?_⟩
  obtain ⟨x,y,z⟩ := bounds (ha i hi.le) (ha (i+1) hi)
  exact separation_height x y z (sep i hi)

end VertexDecision.Narrow
