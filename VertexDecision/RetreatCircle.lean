import VertexDecision.ConnectorOpening

noncomputable section
namespace VertexDecision.Retreat
open Flare Branches Filter Topology

variable {u v w : V2}

theorem lagrange (x y : V2) : dot2 x y ^ 2 + Plane.det x y ^ 2 = sq2 x * sq2 y := by
  simp only [sq2,dot2,Plane.det]
  ring

theorem length_pos (x : V2) (h : x ≠ 0) : 0 < sq2 x := by
  by_contra! bad
  simp only [sq2,dot2] at bad
  exact h (Prod.ext (by change x.1 = 0; nlinarith [sq_nonneg x.2])
    (by change x.2 = 0; nlinarith [sq_nonneg x.1]))

def shadow (u v w : V2) := (sq2 w + sq2 u - sq2 v)/2

def disc (u v w : V2) := sq2 w * sq2 u - shadow u v w ^ 2

def side (u v w : V2) := if Plane.det (u+v) u < 0 then -Real.sqrt (disc u v w)
  else Real.sqrt (disc u v w)

def elbow (u v w : V2) : V2 :=
  ((w.1*shadow u v w - w.2*side u v w)/sq2 w,
   (w.2*shadow u v w + w.1*side u v w)/sq2 w)

theorem center : shadow u v (u+v) = dot2 (u+v) u := by
  simp [shadow,sq2,dot2]; ring

theorem disc_center : disc u v (u+v) = Plane.det (u+v) u ^ 2 := by
  rw [disc,center,← lagrange]; ring

theorem side_center : side u v (u+v) = Plane.det (u+v) u := by
  rw [side,disc_center,Real.sqrt_sq_eq_abs]
  split
  · rename_i h; rw [abs_of_neg h,neg_neg]
  rename_i h
  exact abs_of_nonneg (le_of_not_gt h)

theorem elbow_center (h : 0 < sq2 (u+v)) : elbow u v (u+v) = u := by
  rw [elbow,center,side_center]
  apply Prod.ext <;> dsimp only <;> rw [div_eq_iff h.ne'] <;>
    simp only [sq2,dot2,Plane.det] <;> ring

theorem circles (p : 0 < sq2 w) (h : 0 ≤ disc u v w) :
    sq2 (elbow u v w) = sq2 u ∧ sq2 (w - elbow u v w) = sq2 v := by
  have a : side u v w ^ 2 = disc u v w := by
    unfold side
    split <;> simp only [neg_sq,Real.sq_sqrt h]
  have b : shadow u v w ^ 2 + side u v w ^ 2 = sq2 w * sq2 u := by
    rw [a,disc]; ring
  have x : sq2 (elbow u v w) = sq2 u := by
    calc
      _ = (shadow u v w ^ 2 + side u v w ^ 2)/sq2 w := by
        change (elbow u v w).1 * (elbow u v w).1 + (elbow u v w).2 * (elbow u v w).2 = _
        simp only [elbow]
        field_simp
        simp only [sq2,dot2]
        ring
      _ = _ := by rw [b,mul_div_cancel_left₀ _ p.ne']

  have y : dot2 w (elbow u v w) = shadow u v w := by
    simp only [dot2,elbow]
    field_simp
    simp only [sq2,dot2]
    ring
  refine ⟨x,?_⟩
  rw [show sq2 (w-elbow u v w) = sq2 w + sq2 (elbow u v w) - 2*dot2 w (elbow u v w)
    by simp [sq2,dot2]; ring,x,y,shadow]
  ring

theorem near_centers (h : Plane.det u v ≠ 0) :
    0 < sq2 u ∧ 0 < sq2 v ∧ 0 < sq2 (u+v) ∧ 0 < disc u v (u+v) := by
  have a : Plane.det (u+v) u = -Plane.det u v := by simp [Plane.det]; ring
  have b : u+v ≠ 0 := by
    intro e
    rw [e] at a
    exact h (by simp only [Plane.det,Prod.fst_zero,Prod.snd_zero] at a ⊢; linarith)
  refine ⟨length_pos _ ?_,length_pos _ ?_,length_pos _ b,?_⟩
  · rintro rfl; exact h (by simp [Plane.det])
  · rintro rfl; exact h (by simp [Plane.det])
  rw [disc_center,a,neg_sq]
  exact sq_pos_of_ne_zero h

end VertexDecision.Retreat
