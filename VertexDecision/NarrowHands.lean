import VertexDecision.NarrowPins

noncomputable section
namespace VertexDecision.Narrow
open Flare Branches
open WeakPrecision (cos_le)

def signX (flip : Bool) (x : ℝ) : ℝ := if flip then -x else x

def forward (flip : Bool) (a : Turn) (z : V2) : V2 :=
  a.act (signX flip (z.1-3),3/500-z.2)

def inverse (flip : Bool) (a : Turn) (z : V2) : V2 :=
  (3+signX flip (a.c*z.1+a.s*z.2),3/500+a.s*z.1-a.c*z.2)

theorem inverse_ok (flip : Bool) (a : Turn) (z : V2) :
    forward flip a (inverse flip a z) = z := by
  cases flip <;> apply Prod.ext <;> simp [forward,inverse,signX,Turn.act]
  all_goals first | linear_combination z.1*a.unit | linear_combination z.2*a.unit

theorem forward_ok (flip : Bool) (a : Turn) (z : V2) :
    inverse flip a (forward flip a z) = z := by
  cases flip <;> apply Prod.ext <;> simp [forward,inverse,signX,Turn.act]
  all_goals first | linear_combination (z.1-3)*a.unit | linear_combination (z.2-3/500)*a.unit

def Pin (r : ℝ) (flip : Bool) (a : Turn) : Prop :=
  ∃ n : V2, n ≠ 0 ∧ dot2 n d ≤ 0 ∧ dot2 n (1,r) ≤ 0 ∧
    0 ≤ dot2 n (forward flip a (vertex r 2)) ∧ 0 ≤ dot2 n (forward flip a (vertex r 4))

def Close (a : Turn) := 998/1000 ≤ a.c ∧ 0 ≤ a.s ∧ a.s ≤ 1/20

theorem pin_close {r : ℝ} {a : Turn} {flip : Bool} (pos : 0 < r) (hi : r ≤ 1/50)
    (h : Pin r flip a) : Close a := by
  cases flip
  case false =>
    have z := sector_small pos hi (show InSector r a from h)
    exact ⟨by linarith only [z.1],z.2.1,by linarith only [z.2.2]⟩
  obtain ⟨⟨x,y⟩,nz,hd,hs,l,t⟩ := h
  norm_num [dot2,d] at hd hs
  norm_num [dot2,vertex,model,changeY,forward,signX,Turn.act] at l t
  have yn : 0 ≤ y := by
    by_contra! neg
    linarith only [hd,hs,mul_le_mul_of_nonpos_right hi neg.le,neg]
  have yp : 0 < y := by
    refine lt_of_le_of_ne yn ?_
    intro e
    subst y
    exact nz (Prod.ext (by change x = 0; linarith only [hd,hs]) rfl)
  have xn : x ≤ 0 := by linarith only [hs,mul_pos pos yp]
  let u := x*a.c+y*a.s
  let v := y*a.c-x*a.s
  have un : 0 ≤ u := by unfold u; linarith only [l]
  have sl : u ≤ r*v := by unfold u v; linarith only [t]
  have vn : 0 ≤ v := by
    by_contra! neg
    linarith only [un,sl,mul_neg_of_pos_of_neg pos neg]
  have sn : 0 ≤ y*u-x*v := sub_nonneg.mpr
    ((mul_nonpos_of_nonpos_of_nonneg xn vn).trans (mul_nonneg yp.le un))
  have top : y*u-x*v ≤ 1/20*(x*u+y*v) := by
    have low : -26/1000*y ≤ x := by linarith only [hd,yp]
    have up : u ≤ 1/50*v := sl.trans (mul_le_mul_of_nonneg_right hi vn)
    linarith only [mul_le_mul_of_nonneg_right low vn, mul_le_mul_of_nonneg_right low un,
      mul_le_mul_of_nonneg_left up yp.le, mul_nonneg yp.le vn]
  have norm : 0 < x^2+y^2 := by positivity
  have sn' : 0 ≤ a.s := by
    apply nonneg_of_mul_nonneg_left _ norm
    unfold u v at sn
    linarith only [sn]
  have cap : a.s ≤ 1/20*a.c := by
    apply le_of_mul_le_mul_left _ norm
    unfold u v at top
    linarith only [top]
  have sp : a.s ≤ 1/20 := by linarith only [cap,cos_le a]
  have cp : 0 ≤ a.c := by linarith only [sn',cap]
  exact ⟨by nlinarith only [cp,sp,sn',a.unit],sn',sp⟩

def box (z : V2) : Prop :=
  -1/2 < z.1 ∧ z.1 < 7/2 ∧ -48/100 < z.2 ∧ z.2 < -1/10

def probe (flip : Bool) : V2 := if flip then (11/4,3/10) else (1/4,3/10)

theorem probes {f g : Bool} {a b : Turn} (left : Close a) (right : Close b)
    (bad : f = true ∨ g = true) :
    box (inverse f a (probe f)) ∧ box (forward g b (probe f)) := by
  obtain ⟨ac,an,as'⟩ := left
  obtain ⟨bc,bn,bs⟩ := right
  cases f <;> cases g <;> simp [probe,forward,inverse,signX,box,Turn.act] at bad ⊢
  all_goals repeat' first | constructor | linarith only [ac,an,as',bc,bn,bs,cos_le a,cos_le b]

end VertexDecision.Narrow
