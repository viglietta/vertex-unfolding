import VertexDecision.NarrowRows

noncomputable section
namespace VertexDecision.Ten
open Flare Branches
open Narrow (Small loss)
open WeakPrecision (cos_le)

def penTip (a b : Turn) : V2 :=
  b.act ((2*a.c - 2/25*a.s, -(2*a.s) - 2/25*a.c) - ((18749/6250,-1/100) : V2))

def endTip (r : ℝ) (a b : Turn) : V2 :=
  b.act (2*a.c-3, -(2*a.s)-2*r)

def d0 (r : ℝ) : V2 := (-1,-(3/2*r))
def w0 : V2 := (-1,-2)

def EndSeparated (r : ℝ) (z : V2) : Prop :=
  ∃ n : V2, n ≠ 0 ∧ 0 ≤ dot2 n z ∧ dot2 n (d0 r) ≤ dot2 n z ∧
    dot2 n w0 ≤ dot2 n z

theorem pen_identity (a b : Turn) :
    Narrow.height (penTip a b) =
      1252/625 * (a.c*b.c + a.s*b.s - 1) +
      75006/25000 * (1-b.c) + 171865/1562500*b.s := by
  simp only [Narrow.height, penTip, Turn.act, Prod.fst_sub, Prod.snd_sub]
  ring

theorem end_identity (r : ℝ) (a b : Turn) :
    (endTip r a b).1 + 1 = 1-b.c-2*(1-a.c)*b.c+2*(r+a.s)*b.s := by
  simp only [endTip, Turn.act]
  ring

theorem pen_bounds {a b : Turn} (ha : Small a) (hb : Small b) :
    (penTip a b).1 ≤ -97/100 ∧ -(3/10) ≤ (penTip a b).2 ∧
      (penTip a b).2 ≤ -6/100 := by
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
  simp only [penTip,Turn.act,Prod.fst_sub,Prod.snd_sub]
  refine ⟨?_,?_,?_⟩ <;>
    linarith only [c1,c2,s1,s2,x1,x2,y1,y2,hb.1,hb.2.1,hb.2.2,cos_le b]

theorem pen_step {a b : Turn} (ha : Small a) (hb : Small b)
    (sep : Narrow.Separated (penTip a b)) : b.s ≤ 10*a.s^2 := by
  obtain ⟨x,h,k⟩ := pen_bounds ha hb
  have test := Narrow.separation_height x h k sep
  rw [pen_identity] at test
  nlinarith only [test, (loss ha).2, cos_le b,
    mul_nonneg (sub_nonneg.mpr (cos_le a)) (sub_nonneg.mpr (cos_le b)),
    mul_nonneg ha.2.1 hb.2.1]

theorem end_bounds {a b : Turn} {r : ℝ} (ha : Small a) (hb : Small b)
    (pos : 0 < r) (cap : r ≤ 1/20000) :
    (endTip r a b).1 ≤ -97/100 ∧ -(3/10) ≤ (endTip r a b).2 ∧
      (endTip r a b).2 < -(3/2*r) := by
  have v : 0 ≤ b.c := by linarith only [hb.1]
  have c2 := mul_le_mul (cos_le a) (cos_le b) v zero_le_one
  have s2 := mul_le_mul ha.2.2 hb.2.2 hb.2.1 (by norm_num)
  have x1 := mul_nonneg ha.2.1 v
  have x2 := mul_le_mul ha.2.2 (cos_le b) v (by norm_num)
  have y1 := mul_le_mul_of_nonneg_right ha.1 hb.2.1
  have y2 := mul_le_mul_of_nonneg_right (cos_le a) hb.2.1
  have u := mul_le_mul cap hb.2.2 hb.2.1 (by norm_num)
  have w := mul_le_mul_of_nonneg_left hb.1 pos.le
  have t := mul_le_mul cap (cos_le b) v (by norm_num)
  simp only [endTip,Turn.act]
  refine ⟨?_,?_,?_⟩ <;>
    linarith only [c2,s2,x1,x2,y1,y2,hb.1,hb.2.1,hb.2.2,cos_le b,u,w,t,pos]

theorem end_cut {z : V2} {r : ℝ} (pos : 0 < r) (x : z.1 ≤ -97/100)
    (lo : -(3/10) ≤ z.2) (hi : z.2 < -(3/2*r))
    (sep : EndSeparated r z) : z.1+1 ≤ 0 := by
  obtain ⟨⟨u,v⟩,nz,z0,z1,z2⟩ := sep
  simp only [d0,w0,dot2] at z0 z1 z2
  by_contra! bad
  rcases lt_trichotomy 0 v with a|a|a
  · have un : u ≤ 0 := by
      by_contra! h
      linarith only [z0,mul_neg_of_pos_of_neg h (show z.1 < 0 by linarith only [x]),
        mul_neg_of_pos_of_neg a (show z.2 < 0 by linarith only [hi,pos])]
    linarith only [z1,mul_le_mul_of_nonpos_left bad.le un,mul_lt_mul_of_pos_left hi a]
  · subst v
    have h : u = 0 := by
      rcases lt_trichotomy 0 u with h|h|h
      · linarith only [z0,mul_neg_of_pos_of_neg h (show z.1 < 0 by linarith only [x])]
      · exact h.symm
      · linarith only [z1,mul_neg_of_neg_of_pos h bad]
    exact nz (Prod.ext h rfl)
  rcases le_total 0 u with h|h
  · linarith only [z0,z2,mul_le_mul_of_nonneg_left x h,
      mul_le_mul_of_nonpos_left lo a.le,a]
  linarith only [z2,mul_nonpos_of_nonpos_of_nonneg h bad.le,
    mul_le_mul_of_nonpos_left lo a.le,a]

theorem end_step {a b : Turn} {r L : ℝ} (ha : Small a) (hb : Small b)
    (pos : 0 < r) (cap : r ≤ 1/20000) (scale : 574/1000 ≤ L*r)
    (big : 0 < L) (sep : EndSeparated r (endTip r a b)) :
    b.s ≤ L*a.s^2 := by
  obtain ⟨x,h,k⟩ := end_bounds ha hb pos cap
  have test := end_cut pos x h k sep
  rw [end_identity] at test
  have cut : 2*r*b.s ≤ 2*(1-a.c) := by
    linarith only [test,cos_le b,mul_nonneg ha.2.1 hb.2.1,
      mul_nonneg (sub_nonneg.mpr (cos_le a)) (sub_nonneg.mpr (cos_le b))]
  have u := mul_le_mul_of_nonneg_left cut big.le
  have v := mul_le_mul_of_nonneg_right scale hb.2.1
  have w := mul_le_mul_of_nonneg_left (loss ha).2 big.le
  linarith only [u,v,w,hb.2.1,mul_nonneg big.le (sub_nonneg.mpr (cos_le a))]

theorem strict_tail {a b : Turn} {r : ℝ} (ha : Small a) (hb : Small b)
    (cap : r ≤ 1/20000) (bp : 0 < b.s) (cut : 4*b.s ≤ a.s^2) :
    Narrow.height (penTip a b) < 0 ∧ (endTip r a b).1 + 1 < 0 := by
  rw [pen_identity,end_identity]
  have h : 1-b.c ≤ b.s := by
    nlinarith only [(loss hb).2,bp,mul_le_mul_of_nonneg_right hb.2.2 bp.le]
  have k := mul_le_mul_of_nonneg_right ha.2.2 bp.le
  have c := mul_le_mul_of_nonneg_left (cos_le b) (show 0 ≤ a.c by linarith only [ha.1])
  constructor <;> nlinarith only [h, (loss ha).1, cut, bp,k,c,
    mul_le_mul_of_nonneg_right cap bp.le]

end VertexDecision.Ten
