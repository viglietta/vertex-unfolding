import VertexDecision.ConnectorAxis
import VertexDecision.ConnectorConvex
import VertexDecision.TenShapeBox

noncomputable section
namespace VertexDecision.Ten.Connector
open Flare
variable {L r q : ℝ}

theorem probe {S : Set V2} {D h : ℝ} (cv : Convex ℝ S) (b : 40000 ≤ D)
    (lo : 0 < h) (hi : h ≤ 2) (p : 0 < r) (u : r ≤ 1/20000)
    (left : d0 r ∈ S) (low : w0 ∈ S) (right : ((D,h):V2) ∈ S) : Contains S := by
  intro x y xl xh yl yh
  apply Shape.triangle cv left low right
  · norm_num [d0,Plane.det]
    have g : 0 < x+1 := by linarith
    have j : y+3/2*r < 0 := by linarith
    linarith only [mul_pos g (show 0 < h+3/2*r by linarith),
      mul_neg_of_neg_of_pos j (by linarith : 0 < D+1)]
  · norm_num [d0,w0,Plane.det]
    linarith only [mul_pos (by linarith : 0 < 2-3/2*r) (by linarith : 0 < x+1)]
  norm_num [w0,Plane.det]
  have a := mul_le_mul (show x+1 ≤ 5 by linarith) (show h-y ≤ 3 by linarith)
    (show 0 ≤ h-y by linarith) (by norm_num)
  have c := mul_le_mul (show 1 ≤ 2+y by linarith) (show 20 ≤ D-x by linarith)
    (by norm_num) (by linarith)
  linarith only [a,c]

def far (L h r : ℝ) : V2 := (-1,-5/2*L+2*h+3/2*r)

theorem vertical_edge {S : Set V2} {h : ℝ} (cv : Convex ℝ S)
    (b : 40000 ≤ L) (hi : h ≤ 2) (u : r ≤ 1/20000)
    (d : d0 r ∈ S) (f : far L h r ∈ S) : w0 ∈ S := by
  let a := (2-3/2*r)/(5/2*L-2*h-3*r)
  have k : 0 < 5/2*L-2*h-3*r := by linarith
  have x : 0 ≤ a := div_nonneg (by linarith) k.le
  have y : a ≤ 1 := (div_le_one k).mpr (by linarith)
  have e : a • far L h r + (1-a) • d0 r = w0 := by
    have w : a*(5/2*L-2*h-3*r) = 2-3/2*r := div_mul_cancel₀ _ k.ne'
    ext <;> simp [far,w0,d0] <;> linarith only [w]
  exact e ▸ cv f d x (sub_nonneg.mpr y) (by ring)

def localize (L r q : ℝ) (j : Bool) (i : Fin 10) : V2 :=
  let a := plate L r q i
  if j then (L-a.1,a.2+L*q) else (a.1+2*L,a.2+2*L*r)

theorem Fit.branch (h : Fit L r q) (j : Bool) {S : Set V2}
    (cv : Convex ℝ S) (keep : ∀ i, localize L r q j i ∈ S) :
    Contains S ∧ 0 ∈ S ∧ d0 (if j then q else r) ∈ S ∧ w0 ∈ S := by
  cases j
  · have a : d0 r ∈ S := by
      rw [show d0 r = localize L r q false 0 by ext <;> norm_num [localize,plate,d0] <;> ring]
      exact keep _
    have f : far L (2*L*r) r ∈ S := by
      rw [show far L (2*L*r) r = localize L r q false 9 by ext <;> norm_num [localize,plate,far] <;> ring]
      exact keep _
    have b := vertical_edge cv h.big h.hi.le h.u a f
    refine ⟨probe (D:=2*L) cv (by linarith only [h.big]) (by linarith only [h.lo])
      h.hi.le h.p h.u a b ?_,?_,a,b⟩
    · simpa [localize,plate] using keep 2
    change ((0,0):V2) ∈ S
    simpa [localize,plate] using keep 1
  have a : d0 q ∈ S := by
    rw [show d0 q = localize L r q true 4 by ext <;> norm_num [localize,plate,d0]; ring]
    exact keep _
  have f : far L (L*q) q ∈ S := by
    rw [show far L (L*q) q = localize L r q true 5 by ext <;> norm_num [localize,plate,far]; ring]
    exact keep _
  have b := vertical_edge cv h.big h.hi'.le h.u' a f
  refine ⟨probe cv h.big (by linarith only [h.lo']) h.hi'.le h.p' h.u' a b ?_,?_,a,b⟩
  · simpa [localize,plate] using keep 2
  change ((0,0):V2) ∈ S
  simpa [localize,plate] using keep 3

end VertexDecision.Ten.Connector
