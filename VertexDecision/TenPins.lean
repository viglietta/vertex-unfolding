import VertexDecision.TenJoint

noncomputable section
namespace VertexDecision.Ten
open Flare Branches
open Narrow (Small signX)

structure Slopes (u v w : ℝ) : Prop where
  left : v < u
  right : w < v
  high : u ≤ 251/10000
  mid : v ≤ 1/50
  low : -(15/10000) ≤ w

def Pin (u v w : ℝ) (f : Bool) (a : Turn) : Prop :=
  ∃ n : V2, n ≠ 0 ∧ dot2 n (-1,-u) ≤ 0 ∧ dot2 n (1,v) ≤ 0 ∧
    0 ≤ dot2 n (a.act (signX f (-1),-w)) ∧
    0 ≤ dot2 n (a.act (signX f 1,v))

def Close (a : Turn) : Prop := 998/1000 ≤ a.c ∧ -(1/20) ≤ a.s ∧ a.s ≤ 1/20

private theorem normal {x y u v : ℝ} (sep : v < u)
    (lo : -(u*y) ≤ x) (hi : x ≤ -(v*y)) : 0 ≤ y := by
  by_contra! h
  linarith only [lo,hi,mul_lt_mul_of_neg_right sep h]

theorem pin_angles {a : Turn} {f : Bool} {u v w : ℝ}
    (h : Slopes u v w) (s : Pin u v w f a) :
    Close a ∧ (f = false → Small a ∧ a.s ≤ u+15/10000) := by
  obtain ⟨⟨x,y⟩,nz,hd,hs,l,t⟩ := s
  simp only [dot2] at hd hs
  have yl : -(u*y) ≤ x := by linarith only [hd]
  have yh : x ≤ -(v*y) := by linarith only [hs]
  have yp : 0 ≤ y := normal h.left yl yh
  let i := x*a.c+y*a.s
  let j := y*a.c-x*a.s
  have range : (f = false ∧ -(v*j) ≤ i ∧ i ≤ -(w*j)) ∨
      (f = true ∧ w*j ≤ i ∧ i ≤ v*j) := by
    cases f
    · left
      norm_num [dot2,Turn.act,signX] at l t
      refine ⟨rfl,?_,?_⟩ <;> unfold i j <;> linarith only [l,t]
    right
    norm_num [dot2,Turn.act,signX] at l t
    refine ⟨rfl,?_,?_⟩ <;> unfold i j <;> linarith only [l,t]
  have jp : 0 ≤ j := by
    rcases range with ⟨_,k,e⟩|⟨_,k,e⟩
    · exact normal h.right k e
    by_contra! neg
    linarith only [k,e,mul_lt_mul_of_neg_right h.right neg]
  have xl : -(251/10000*y) ≤ x := by
    linarith only [yl,mul_le_mul_of_nonneg_right h.high yp]
  have xh : x ≤ 251/10000*y := by
    linarith only [yh,mul_le_mul_of_nonneg_right (h.low.trans h.right.le) yp,yp]
  have bound : -(1/50*j) ≤ i ∧ i ≤ 1/50*j := by
    have kw := mul_le_mul_of_nonneg_right h.low jp
    have kv := mul_le_mul_of_nonneg_right h.mid jp
    rcases range with ⟨_,k,e⟩|⟨_,k,e⟩ <;> constructor <;> linarith only [kw,kv,jp,k,e]
  let N := x^2+y^2
  have np : 0 < N := by
    have : 0 < y := by
      refine lt_of_le_of_ne yp ?_
      intro e
      exact nz (Prod.ext (by change x = 0; linarith only [xl,xh,e]) e.symm)
    unfold N
    positivity
  have sq : i^2+j^2=N := by
    unfold i j N
    linear_combination (x^2+y^2)*a.unit
  have cap : y*j ≤ N := by
    have n : y^2 ≤ N := by unfold N; linarith only [sq_nonneg x]
    nlinarith only [n,sq,sq_nonneg i,sq_nonneg (y-j)]
  have det : y*i-x*j = N*a.s := by unfold N i j; ring
  have cp : 0 ≤ a.c := by
    have l1 := mul_nonneg (sub_nonneg.mpr xl) (sub_nonneg.mpr bound.1)
    have l2 := mul_nonneg (sub_nonneg.mpr xh) (sub_nonneg.mpr bound.2)
    have eq : x*i+y*j = N*a.c := by unfold N i j; ring
    apply nonneg_of_mul_nonneg_right _ np
    linarith only [l1,l2,eq,mul_nonneg yp jp]
  have sh : a.s ≤ 1/20 := by
    apply le_of_mul_le_mul_left _ np
    linarith only [det,cap,np,mul_le_mul_of_nonneg_left bound.2 yp,
      mul_le_mul_of_nonneg_right xl jp]
  have sl : -(1/20) ≤ a.s := by
    apply le_of_mul_le_mul_left _ np
    linarith only [det,cap,np,mul_le_mul_of_nonneg_left bound.1 yp,
      mul_le_mul_of_nonneg_right xh jp]
  refine ⟨⟨by nlinarith only [a.unit,sl,sh,cp],sl,sh⟩,?_⟩
  intro direct
  obtain ⟨il,ih⟩ : -(v*j) ≤ i ∧ i ≤ -(w*j) := by
    simpa [direct] using range
  have an : 0 ≤ a.s := by
    apply nonneg_of_mul_nonneg_right _ np
    linarith only [det,mul_le_mul_of_nonneg_left il yp,mul_le_mul_of_nonneg_right yh jp]
  have u0 : 0 ≤ u+15/10000 := by linarith only [h.low,h.left,h.right]
  have up : a.s ≤ u+15/10000 := by
    apply le_of_mul_le_mul_left _ np
    linarith only [det,mul_le_mul_of_nonneg_left ih yp,mul_le_mul_of_nonneg_right yl jp,
      mul_le_mul_of_nonneg_right h.low (mul_nonneg yp jp),
      mul_le_mul_of_nonneg_left cap u0]
  have ah : a.s ≤ 27/1000 := by linarith only [up,h.high]
  exact ⟨⟨by nlinarith only [a.unit,an,ah,cp],an,ah⟩,up⟩

def angles (r : ℝ) (n i : ℕ) : ℝ × ℝ × ℝ :=
  if i = n+2 then (3/2*r,r,997/1350*r)
  else if i = n+1 then (625/24951,-r/50,-25/16874)
  else (625/24951,1/50,0)

theorem slopes {r : ℝ} (pr : 0 < r) (ur : r ≤ 1/20000) (n i : ℕ) :
    Slopes (angles r n i).1 (angles r n i).2.1 (angles r n i).2.2 := by
  unfold angles
  split
  · constructor <;> dsimp <;> linarith only [pr,ur]
  split <;> constructor <;> dsimp <;> linarith only [pr,ur]

end VertexDecision.Ten
