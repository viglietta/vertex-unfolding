import VertexDecision.Width

noncomputable section
namespace VertexDecision
open Flare

structure Arms (θ L : ℝ) (a b : V3) : Prop where
  left : 40*L ≤ θ*(-a.1)
  right : 40*L ≤ θ*b.1
  low : L ≤ a.2.2 ∧ L ≤ b.2.2
  high : a.2.2 ≤ 2*L ∧ b.2.2 ≤ 2*L
  transverse : |a.2.1| ≤ 2*L ∧ |b.2.1| ≤ 2*L

namespace Arms
variable {B θ L : ℝ} {a b : V3}

private theorem helper {x y r : ℝ} (hL : 0 < L)
    (hx : 40*L ≤ θ*x) (hy : 40*L ≤ θ*y)
    (hr : r ≤ 8*L^2) : r ≤ θ^2/100*(x*y) := by
  have u := mul_le_mul hx hy (by positivity) (by linarith)
  nlinarith

private theorem angle {x y d l r : ℝ} (xp : 0 < x) (yp : 0 < y)
    (th : 0 < θ) (small : θ ≤ 1/10)
    (da : (1-θ^2/100)*(x*y) ≤ d)
    (lp : 0 ≤ l) (rp : 0 ≤ r)
    (la : l ≤ (1+θ^2/100)*x^2) (ra : r ≤ (1+θ^2/100)*y^2) :
    0 < d ∧ 4*(l*r-d^2) ≤ (θ*d)^2 ∧ 49*(l*r) < 64*d^2 := by
  have t : θ^2 ≤ 1/100 := by nlinarith
  have h : 1/2*(x*y) ≤ d := by
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) da
  have dp : 0 < d := lt_of_lt_of_le (by positivity) h
  have h1 := mul_le_mul la ra rp (lp.trans la)
  have h2 := pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) da 2
  have h3 := pow_le_pow_left₀ (by positivity) h 2
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg θ)
  have h5 : 4*(l*r-d^2) ≤ (θ*d)^2 := by
    nlinarith only [h1,h2,h4, sq_nonneg (θ*(x*y))]
  refine ⟨dp,h5,?_⟩
  nlinarith only [h5, mul_le_mul_of_nonneg_right t (sq_nonneg d),sq_pos_of_pos dp]

private theorem area (A : Arms θ L a b) (hl : 0 < L)
    (xa : 0 < -a.1) (xb : 0 < b.1) :
    L^2*(-a.1+b.1)^2 ≤ sq3 a*sq3 b - (-dot3 a b)^2 := by
  have p : L*(-a.1+b.1) ≤ b.1*a.2.2 - a.1*b.2.2 := by
    nlinarith [mul_le_mul_of_nonneg_left A.low.1 xb.le,
      mul_le_mul_of_nonneg_left A.low.2 xa.le]
  have v := pow_le_pow_left₀ (by positivity) p 2
  unfold sq3 dot3
  nlinarith only [v,sq_nonneg (a.1*b.2.1-b.1*a.2.1),
    sq_nonneg (a.2.1*b.2.2-b.2.1*a.2.2)]

theorem metrics (A : Arms θ L a b) (hb : 0 < B) (ht : 0 < θ)
    (small : θ ≤ 1/10) (hl : 0 < L) (large : 200*B ≤ θ*L) :
    PanelMetric B θ (sq3 (b-a)) (sq3 a) (sq3 b) ∧
    dot3 a b < 0 ∧ 49 * (sq3 a * sq3 b) < 64 * (dot3 a b)^2 ∧
      (100 * B)^2 * sq3 (b-a) < sq3 a * sq3 b - (dot3 a b)^2 := by
  let x := -a.1
  let y := b.1
  let d := -dot3 a b
  let l := sq3 a
  let r := sq3 b
  let s := sq3 (b-a)
  have ax : 40*L ≤ θ*x := A.left
  have ay : 40*L ≤ θ*y := A.right
  have xp : 0 < x := pos_of_mul_pos_right (by linarith : 0 < θ*x) ht.le
  have yp : 0 < y := pos_of_mul_pos_right (by linarith : 0 < θ*y) ht.le
  have xbig : 40*L ≤ x := by nlinarith
  have ybig : 40*L ≤ y := by nlinarith
  have a1 := abs_le.mp A.transverse.1
  have b1 := abs_le.mp A.transverse.2
  have a2 := A.low.1
  have a3 := A.high.1
  have b2 := A.low.2
  have b3 := A.high.2
  have al := sq_le_sq' a1.1 a1.2
  have bl := sq_le_sq' b1.1 b1.2
  have ah := pow_le_pow_left₀ (hl.le.trans a2) a3 2
  have bh := pow_le_pow_left₀ (hl.le.trans b2) b3 2
  have ap : l = x^2 + a.2.1^2 + a.2.2^2 := by unfold l x sq3 dot3; ring
  have bp : r = y^2 + b.2.1^2 + b.2.2^2 := by unfold r y sq3 dot3; ring
  have ep : d = x*y - (a.2.1*b.2.1+a.2.2*b.2.2) := by unfold d x y dot3; ring
  have lp : 0 ≤ l := by rw [ap]; positivity
  have rp : 0 ≤ r := by rw [bp]; positivity
  have da : (1-θ^2/100)*(x*y) ≤ d := by
    have bound : a.2.1*b.2.1+a.2.2*b.2.2 ≤ 8*L^2 := by
      nlinarith only [al,bl,ah,bh,sq_nonneg (a.2.1-b.2.1),sq_nonneg (a.2.2-b.2.2)]
    linarith [helper hl ax ay bound]
  have la : l ≤ (1+θ^2/100)*x^2 := by
    nlinarith only [helper hl ax ax (by linarith : a.2.1^2+a.2.2^2 ≤ 8*L^2),ap]
  have ra : r ≤ (1+θ^2/100)*y^2 := by
    nlinarith only [helper hl ay ay (by linarith : b.2.1^2+b.2.2^2 ≤ 8*L^2),bp]
  obtain ⟨dp,ang,wide⟩ := angle xp yp ht small da lp rp la ra
  have se : s = l+r+2*d := by
    simp only [s,l,r,d,sq3,dot3,Prod.fst_sub,Prod.snd_sub]
    ring
  have sp : 0 < s := by linarith
  have sb : s ≤ 2*(x+y)^2 := by
    have v : s = (x+y)^2+(b.2.1-a.2.1)^2+(b.2.2-a.2.2)^2 := by
      simp only [s,x,y,sq3,dot3,Prod.fst_sub,Prod.snd_sub]
      ring
    have w := sq_le_sq' (by linarith : -(4*L) ≤ b.2.1-a.2.1)
      (by linarith : b.2.1-a.2.1 ≤ 4*L)
    have z := sq_le_sq' (by linarith : -L ≤ b.2.2-a.2.2)
      (by linarith : b.2.2-a.2.2 ≤ L)
    nlinarith only [v,w,z,pow_le_pow_left₀ (by positivity : 0 ≤ 80*L)
      (by linarith : 80*L ≤ x+y) 2,sq_nonneg L]
  have ar : L^2*(x+y)^2 ≤ l*r-d^2 := A.area hl xp yp
  have alt : (100*B)^2*s ≤ θ^2*(l*r-d^2) := by
    have p := mul_le_mul (pow_le_pow_left₀ (by positivity) large 2)
      sb sp.le (by positivity)
    nlinarith only [p,mul_le_mul_of_nonneg_left ar (sq_nonneg θ),
      mul_nonneg (sq_nonneg B) sp.le]
  have lt : (100*B)^2*s < l*r-d^2 := by
    have pos : 0 < l*r-d^2 := lt_of_lt_of_le (by positivity) ar
    exact alt.trans_lt (mul_lt_of_lt_one_left pos (by nlinarith))
  have id : s*l-((s+l-r)/2)^2 = l*r-d^2 := by rw [se]; ring
  have e : (s+l-r)/2 = l+d := by linarith
  have f : (s+r-l)/2 = r+d := by linarith
  have d0 : dot3 a b = -d := neg_neg _ |>.symm
  rw [d0]
  change PanelMetric B θ s l r ∧ -d < 0 ∧ 49*(l*r) < 64*(-d)^2 ∧
    (100*B)^2*s < l*r-(-d)^2
  refine ⟨⟨sp,by linarith,by linarith,by rw [id]; exact alt,?_,?_⟩,
    by linarith,by simpa only [neg_sq] using wide,by simpa only [neg_sq] using lt⟩
  · rw [id,e]
    exact ang.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith) ht.le) 2)
  · rw [id,f]
    exact ang.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith) ht.le) 2)

end Arms
end VertexDecision
