import VertexDecision.DiskShortRoofSeat

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile.Roof
open Flare StrictTree Branches
open scoped Classical
set_option maxHeartbeats 550000

variable {c : Profile} {t q : ℝ} {W : V3} {o i : Index} {z : V2}

open Profile.Path

variable {s : Path c t W o z} {D : ShortBand.Panel → Pt → V2}

theorem norm_sq {u v : V2} {r : ℝ} (a : sq2 (u-v) ≤ r^2) (p : 0 ≤ r) : ‖u-v‖ ≤ r := by
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff]
  simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub] at a
  exact ⟨abs_le_of_sq_le_sq (by linarith only [a,sq_nonneg (u.2-v.2)]) p,
    abs_le_of_sq_le_sq (by linarith only [a,sq_nonneg (u.1-v.1)]) p⟩

theorem closed_bound {S : Set V2} {a : V2} {r : ℝ}
    (h : ∀ x ∈ S, ‖x-a‖ ≤ r) : ∀ x ∈ convexHull ℝ S, ‖x-a‖ ≤ r := by
  simp only [← dist_eq_norm,← Metric.mem_closedBall] at h ⊢
  exact fun _ e => convexHull_min (fun y hy => h y hy) (convex_closedBall a r) e

theorem side_bound (h : Stage s D) (near : c.Close t) (ok : c.C.Valid q) (tp : 0 < t)
    (i : Index) : ∀ y ∈ shape c D (side i),
      ‖y-D (side i) (band i)‖ ≤ 14*c.C.M*t := by
  have mp : 0 < c.C.M := by linarith only [c.C.big]
  apply closed_bound
  rintro _ ⟨x,hx,rfl⟩
  rw [norm_sub_rev]
  apply norm_sq _ (by positivity)
  rw [h.laid.metric (side i) (band i) x (.inl rfl) hx]
  have u := (c.indexed (t:=t) (W:=W) (side i) _).2 ⟨_,hx,rfl⟩
  have le (k : Index) : sq3 (c.point t i - c.foot k) ≤ (14*c.C.M*t)^2 := by
    have g : DiskArms.Ray c.C.M t (c.foot k) (c.point t i) :=
      ⟨_,_,near.nearby i k,ok.speed _,rfl⟩
    apply (DiskStrict.ray_sq g c.C.big tp).le.trans
    exact pow_le_pow_left₀ (by positivity) (by linarith only [mul_pos mp tp]) _
  change sq3 (c.point t i - c.pos t W x) ≤ _
  rcases u with u|u|u|u <;> rw [u]
  · exact le _
  · exact le _
  · rw [show (side i).2 = i from rfl,sub_self]
    simpa [sq3,dot3] using sq_nonneg (14*c.C.M*t)
  exact (DiskStrict.ray_base (near.ray ok _) (near.ray ok _) c.C.big tp).le

theorem Stage.side_low (h : Stage s D) (near : c.Close t) (ok : c.C.Valid q)
    (tp : 0 < t) (ne : i ≠ o) (y : V2) (hy : y ∈ shape c D (side i)) : y.2 < z.2 := by
  obtain ⟨j,rfl⟩ := (labels o).2 i
  have mp : 0 < c.C.M := by linarith only [c.C.big]
  have high := s.initial_height mp tp (i:=j) (fun e => ne ((congrArg _ e).trans (first o)))
  have lo := side_bound h near ok tp _ y hy
  obtain ⟨g,p,l,r,e,d⟩ := h.face j
  rw [d] at lo
  change ‖y-g (c.point t (label o j))‖ ≤ _ at lo
  rw [l] at lo
  have le := (norm_snd_le (y - (s.part j.1).base j.2)).trans lo
  rw [Prod.snd_sub,Real.norm_eq_abs] at le
  linarith only [high,mul_pos mp tp,(abs_le.mp le).2]

theorem Stage.cap_low (h : Stage s D) (tp : 0 < t)
    (i : Index) (y : V2) (hy : y ∈ shape c D (cap i)) : y.2 ≤ z.2 := by
  obtain ⟨⟨j,b⟩,rfl⟩ := (labels o).2 i
  have mp : 0 < c.C.M := by linarith only [c.C.big]
  have le := neg_le_neg_iff.mp ((s.descending mp tp).monotone (Fin.zero_le j))
  rw [s.first] at le
  have p := s.fits j
  have line := p.spans.2.2.1.symm.trans_le le
  cases b
  · change y ∈ convexHull ℝ (StrictTree.corners _ _ (order o (j,1))) at hy
    rw [h.laid.polygon] at hy
    exact ((p.caps mp tp).1 y hy).2.trans line
  change y ∈ convexHull ℝ (StrictTree.corners _ _ (order o (j,2))) at hy
  rw [h.laid.polygon] at hy
  obtain ⟨a,ha,e,f⟩ := p.2.2.1
  have l : (s.part j).q.2 < (s.part j).w.2 := by
    rw [← f,← e]
    simp only [DiskStrict.diagonal]
    linarith only [ha,mul_pos mp tp]
  have m := p.2.2.2.vBelow.trans l
  have bound := DiskStrict.extreme (n:=(0,1)) (p:=(s.part j).w) (x:=(s.part j).q)
    (y:=(s.part j).v) (by simpa [dot2] using l) (by simpa [dot2] using m) y hy
  have u : y.2 ≤ (s.part j).w.2 := by simpa [dot2] using bound.1
  exact u.trans ((p.drops mp tp).1.le.trans line)

theorem Stage.ceiling (h : Stage s D) (near : c.Close t) (ok : c.C.Valid q)
    (tp : 0 < t) (f : ShortBand.Panel) (ne : f ≠ side o)
    (y : V2) (hy : y ∈ shape c D f) : y.2 ≤ z.2 := by
  rcases f with ⟨_|_,i⟩
  · exact (h.side_low near ok tp (fun e => ne (congrArg side e)) y hy).le
  exact h.cap_low tp i y hy

end VertexDecision.DiskSection.ShortBand.Profile.Roof
