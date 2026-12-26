import VertexDecision.NarrowOctagon

noncomputable section
namespace VertexDecision.Narrow
open Flare Branches
open WeakPrecision (cos_le)

def mount (a : Turn) (z : V2) : V2 :=
  a.act (z.1-3,3/500-z.2)

theorem mount_pin (a : Turn) (r : ℝ) : mount a (vertex r 3) = 0 := by
  ext <;> norm_num [vertex,model,changeY,mount,Turn.act]

theorem mount_twice (a b : Turn) (r : ℝ) :
    mount b (mount a (vertex r 5)) = tip a b := by
  ext <;> norm_num [vertex,model,changeY,mount,Turn.act,tip] <;> ring

def InSector (r : ℝ) (a : Turn) : Prop :=
  ∃ n : V2, n ≠ 0 ∧ dot2 n d ≤ 0 ∧ dot2 n (1,r) ≤ 0 ∧
    0 ≤ dot2 n (mount a (vertex r 2)) ∧ 0 ≤ dot2 n (mount a (vertex r 4))

theorem sector_small {r : ℝ} {a : Turn} (pos : 0 < r) (hi : r ≤ 1/50)
    (h : InSector r a) : Small a := by
  obtain ⟨⟨x,y⟩,nz,hd,hs,l,t⟩ := h
  norm_num [dot2,d] at hd hs
  norm_num [dot2,vertex,model,changeY,mount,Turn.act] at l t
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
  have un : u ≤ 0 := by unfold u; linarith only [l]
  have sl : 0 ≤ u + r*v := by unfold u v; linarith only [t]
  have vn : 0 ≤ v := by
    by_contra! neg
    linarith only [un,sl,mul_neg_of_pos_of_neg pos neg]
  have sn : 0 ≤ y*u-x*v := by
    linarith only [mul_nonneg yp.le sl,mul_nonpos_of_nonpos_of_nonneg hs vn]
  have top : y*u-x*v ≤ 26/1000*(x*u+y*v) := by
    have low : -26/1000*y ≤ x := by linarith only [hd,yp]
    linarith only [mul_nonpos_of_nonneg_of_nonpos yp.le un,
      mul_le_mul_of_nonneg_right low vn,mul_nonneg_of_nonpos_of_nonpos xn un]
  have norm : 0 < x^2+y^2 := by positivity
  have sn' : 0 ≤ a.s := by
    apply nonneg_of_mul_nonneg_left _ norm
    unfold u v at sn
    linarith only [sn]
  have cap : a.s ≤ 26/1000*a.c := by
    apply le_of_mul_le_mul_left _ norm
    unfold u v at top
    linarith only [top]
  have sp : a.s ≤ 27/1000 := by linarith only [cap,cos_le a]
  have cp : 0 ≤ a.c := by linarith only [sn',cap]
  exact ⟨by nlinarith only [cp,sp,sn',a.unit],sn',sp⟩

def PairApart (a b : Turn) (r : ℝ) (S : Set V2) : Prop :=
  ∃ (n : V2) (t : ℝ), n ≠ 0 ∧ (∀ z ∈ S, dot2 n z ≤ t) ∧
    ∀ i, t ≤ dot2 n (mount b (mount a (vertex r i)))

theorem tip_separated {a b : Turn} {r : ℝ} {S : Set V2}
    (apart : PairApart a b r S) (p0 : 0 ∈ S) (pd : d ∈ S) (pw : w ∈ S) :
    Separated (tip a b) := by
  obtain ⟨n,t,nz,c,h⟩ := apart
  have mid := h 5
  rw [mount_twice] at mid
  have lo : 0 ≤ t := by simpa [dot2] using c 0 p0
  exact ⟨n,nz,lo.trans mid,(c d pd).trans mid,(c w pw).trans mid⟩

structure MountedRow (a : ℕ → Turn) (r : ℕ → ℝ) (S : ℕ → Set V2) (m : ℕ) : Prop where
  range : ∀ i, i ≤ m → 0 < r i ∧ r i ≤ 1/50
  pins : ∀ i, i ≤ m → InSector (r i) (a i)
  ends : ∀ i, i < m → 0 ∈ S i ∧ d ∈ S i ∧ w ∈ S i
  apart : ∀ i, i < m → PairApart (a i) (a (i+1)) (r i) (S i)

theorem mounted_row {a : ℕ → Turn} {r : ℕ → ℝ} {S : ℕ → Set V2} {m : ℕ}
    (h : MountedRow a r S m) : Row a m := by
  apply geometric_row
  · exact fun i k => sector_small (h.range i k).1 (h.range i k).2 (h.pins i k)
  intro i k
  obtain ⟨e,f,g⟩ := h.ends i k
  exact tip_separated (h.apart i k) e f g

theorem mounted_precision {a : ℕ → Turn} {r : ℕ → ℝ} {S : ℕ → Set V2} {m : ℕ}
    (h : MountedRow a r S m) : 9*(a m).s < (1/2 : ℝ) ^ (2 ^ (m+1) : ℕ) :=
  row_bound (mounted_row h)

end VertexDecision.Narrow
