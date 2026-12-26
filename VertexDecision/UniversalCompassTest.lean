import VertexDecision.UniversalCompassCut
import VertexDecision.Strip

noncomputable section
namespace VertexDecision.Universal.Compass
open Flare Tilt VertexDecision.Dyadic SmallRoot
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {S : Set V2} {w : ℝ}

def area (x y : V2) := Plane.det x y ^ 2 / sq2 x

def passes (S : Set V2) (w : ℝ) :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ i ∈ S, ∃ j ∈ S, w^2 < area (a-b) (i-j)

theorem length_pos {a : V2} (h : a ≠ 0) : 0 < sq2 a := by
  by_contra! k
  apply h
  change a.1*a.1+a.2*a.2 ≤ 0 at k
  ext <;> simp <;> nlinarith only [k,sq_nonneg a.1,sq_nonneg a.2]

theorem check (u : ExceedsWidth S w) (p : 0 ≤ w) : passes S w := by
  intro a ha b hb d
  let z := a-b
  have l : 0 < sq2 z := length_pos (sub_ne_zero.mpr d)
  let s := Real.sqrt (sq2 z)
  have q : 0 < s := Real.sqrt_pos.mpr l
  have sq : s^2 = sq2 z := Real.sq_sqrt l.le
  let v := (-z.2/s,z.1/s)
  have norm : sq2 v = 1 := by
    simp only [sq2,dot2,v]
    field_simp
    unfold sq2 dot2 at sq
    linarith only [sq]
  obtain ⟨i,f,j,g,t⟩ := u v norm
  refine ⟨i,f,j,g,?_⟩
  have e : dot2 v (i-j) = Plane.det z (i-j) / s := by
    simp only [dot2,v,Plane.det]
    ring
  have r := pow_lt_pow_left₀ t p (by decide : 2 ≠ 0)
  rw [e,div_pow,sq] at r
  exact r

theorem witness (h : passes S w) (a b : V2) (ha : a ∈ S) (hb : b ∈ S) (d : a ≠ b)
    {v : V2} (len : 1 ≤ sq2 v) (perp : dot2 v (a-b) = 0) :
    ∃ i ∈ S, ∃ j ∈ S, w < dot2 v (i-j) := by
  obtain ⟨i,f,j,g,t⟩ := h a ha b hb d
  have pos := length_pos (sub_ne_zero.mpr d)
  have r := (lt_div_iff₀ pos).mp t
  have eq : sq2 (a-b) * dot2 v (i-j) ^ 2 = sq2 v * Plane.det (a-b) (i-j) ^ 2 := by
    generalize a-b = x at perp ⊢
    generalize i-j = y
    simp only [sq2,Plane.det,dot2] at perp ⊢
    linear_combination (2*(v.1*y.1+v.2*y.2)*(x.1*y.1+x.2*y.2) - (v.1*x.1+v.2*x.2)*(y.1*y.1+y.2*y.2))*perp
  have k : w^2 < dot2 v (i-j)^2 := by
    apply lt_of_mul_lt_mul_left _ pos.le
    rw [eq,mul_comm (sq2 (a-b))]
    exact r.trans_le (le_mul_of_one_le_left (sq_nonneg _) len)
  rcases lt_or_gt_of_ne (show dot2 v (i-j) ≠ 0 from fun e => by
    rw [e] at k; nlinarith) with e|e
  · refine ⟨j,g,i,f,?_⟩
    have t : dot2 v (j-i) = -dot2 v (i-j) := by simp [dot2];ring
    rw [t]
    nlinarith
  exact ⟨i,f,j,g,by nlinarith⟩

theorem positive (h : passes S w) (p : 0 ≤ w) (z : ∃ a ∈ S, ∃ b ∈ S, a ≠ b)
    (v : V2) (len : sq2 v = 1) : ∃ i ∈ S, ∃ j ∈ S, 0 < dot2 v (i-j) := by
  obtain ⟨i,f,j,g,t⟩ := z
  rcases lt_trichotomy (dot2 v (i-j)) 0 with q|q|q
  · refine ⟨j,g,i,f,?_⟩
    rw [show dot2 v (j-i) = -dot2 v (i-j) by simp [dot2];ring]
    exact neg_pos.mpr q
  · obtain ⟨a,b,c,d,e⟩ := witness h _ _ f g t len.ge q
    exact ⟨a,b,c,d,p.trans_lt e⟩
  exact ⟨i,f,j,g,q⟩

end VertexDecision.Universal.Compass
