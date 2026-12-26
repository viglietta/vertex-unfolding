import VertexDecision.DiskShortRoofHeight

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile.Roof
open Flare StrictTree Branches
open scoped Classical
set_option maxHeartbeats 550000

variable {c : Profile} {t q : ℝ} {W : V3} {o i : Index} {z : V2}

open Profile.Path

variable {s : Path c t W o z} {D : ShortBand.Panel → Pt → V2}

theorem Stage.tilted (h : Stage s D) (near : c.Close t) (ok : c.C.Valid q)
    (tp : 0 < t) (tr : triangle c o) {k : ℝ} (small : |k| ≤ 1/(1000*c.C.M)) :
    ∀ y ∈ shape c D (side o), DiskStrict.Exposed (k,1) (seat c D o) y := by
  have mp : 0 < c.C.M := by linarith only [c.C.big]
  have base : (D (side o) (band o)).2 = z.2 ∧
      (D (side o) (band (next o))).2 = z.2 := by
    have b : order o (0,0) = side o := home o
    have a := h.laid (0,0)
    have l := a.left.2
    have r := a.right.2
    rw [b] at l r
    have f : beginAt o 0 = o := first o
    change D (side o) (band (beginAt o 0)) = (s.part 0).a at l
    change D (side o) (band (next (beginAt o 0))) = (s.part 0).p at r
    rw [f] at l r
    rw [l,r,← (s.fits 0).spans.2.2.1,s.first]
    exact ⟨rfl,rfl⟩
  apply DiskStrict.exposed_hull
  rintro _ ⟨x,hx,rfl⟩
  by_cases e : x = shoulder c o
  · subst x
    exact ⟨le_rfl,fun _ => rfl⟩
  have low : (D (side o) x).2 = z.2 := by
    change has c.g (side o) x at hx
    rcases x with j|(_|j)
    · rcases hx.2 with a|a
      · exact (e (congrArg Sum.inl a.symm)).elim
      exact (e (congrArg Sum.inl (tr.trans a).symm)).elim
    · exact (Bool.false_ne_true hx).elim
    rcases hx with rfl|rfl
    · exact base.1
    exact base.2
  let a := D (side o) (band o)
  let u := D (side o) x
  let v := seat c D o
  have wide : ‖u-v‖ ≤ 28*c.C.M*t := by
    have l := side_bound h near ok tp o u (subset_convexHull ℝ _ ⟨_,hx,rfl⟩)
    have r := side_bound h near ok tp o v (shape_on o)
    exact (norm_sub_le_norm_sub_add_norm_sub u a v).trans
      (by rw [norm_sub_rev a]; unfold a; linarith only [l,r])
  have w := (norm_fst_le (u-v)).trans wide
  rw [Prod.fst_sub,Real.norm_eq_abs] at w
  have a1 := (abs_mul k (u.1-v.1)).le.trans (mul_le_mul small w (abs_nonneg _) (by positivity))
  rw [show 1/(1000*c.C.M)*(28*c.C.M*t) = 28*t/1000 by field_simp] at a1
  have strict : dot2 (k,1) u < dot2 (k,1) v := by
    have high : z.2+3*t/8 < v.2 := (h.places near ok tp).above
    change u.2 = z.2 at low
    simp only [dot2,one_mul]
    linarith only [(abs_le.mp a1).2,low,high,tp]
  exact ⟨strict.le,fun e => (strict.ne e).elim⟩

end VertexDecision.DiskSection.ShortBand.Profile.Roof
