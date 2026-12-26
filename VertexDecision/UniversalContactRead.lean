import VertexDecision.UniversalContactSupport
import VertexDecision.UniversalShort
import VertexDecision.Heights
import VertexDecision.TreeMotion

noncomputable section
namespace VertexDecision.Ten.Contact
open Flare End

variable {d δ j t s : ℝ} {S : Set V2}

open Lock.Plate

variable {u v p q x y : V2}

theorem compare_hull (ax : Slide.Axes u v) (p : V2) (d δ j t : ℝ) :
    convexHull ℝ (compareAt d δ j t p u v) = centered p u v (23/8+t) '' compareSet d δ j t :=
  StrictTree.move_hull (center_rigid ax p _) _

theorem tip_hull (ax : Slide.Axes u v) (p : V2) (d δ : ℝ) :
    convexHull ℝ (tipAt d δ p u v) = centered p u v (23/8-δ) '' tipSet d δ :=
  StrictTree.move_hull (center_rigid ax p _) _

theorem compare_pts (a : Range d δ) (j : ℝ) (small : |t| ≤ 2*δ^2) (ax : Slide.Axes u v) (p : V2) :
    let S := convexHull ℝ (compareAt d δ j t p u v)
    p-(1/10:ℝ) • (u+j • v) ∈ S ∧ p+(1/10:ℝ) • (u+j • v) ∈ S ∧
    p ∈ S ∧ p-(2:ℝ) • v ∈ S := by
  obtain ⟨l,r,b,h⟩ := comparison_controls a j small
  rw [compare_hull ax]
  refine ⟨⟨_,l,?_⟩,⟨_,r,?_⟩,⟨_,b,?_⟩,⟨_,interior_subset h,?_⟩⟩ <;>
    apply Prod.ext <;> simp [centered,world,Lock.place] <;> ring

theorem tip_pts (a : Range d (s^2)) (pos : 0 < s) (small : s ≤ 1/1000000000)
    (ax : Slide.Axes u v) (p : V2) :
    let S := convexHull ℝ (tipAt d (s^2) p u v)
    p ∈ S ∧ p+(1/2:ℝ) • (u-s • v) ∈ S ∧ p+(1/2:ℝ) • (-u-s • v) ∈ S := by
  obtain ⟨o,r,l⟩ := tether_controls a pos small
  rw [tip_hull ax]
  refine ⟨⟨_,o,?_⟩,⟨_,interior_subset r,?_⟩,⟨_,interior_subset l,?_⟩⟩ <;>
    apply Prod.ext <;> simp [centered,world,Lock.place] <;> ring

theorem open_three {x y z : V2} (cv : Convex ℝ S) (l : x ∈ S) (r : y ∈ S) (b : z ∈ S)
    (ne : Plane.det (y-x) (z-x) ≠ 0) : (interior S).Nonempty := by
  have o := volume l r b ne
  rw [cv.convexHull_eq] at o
  exact o

theorem compare_open (a : Range d δ) (j : ℝ) (small : |t| ≤ 2*δ^2)
    (ax : Slide.Axes u v) (p : V2) :
    (interior (convexHull ℝ (compareAt d δ j t p u v))).Nonempty := by
  obtain ⟨l,r,_,b⟩ := compare_pts a j small ax p
  apply open_three (convex_convexHull ℝ _) l r b
  convert mul_ne_zero (by norm_num : (-2/5:ℝ) ≠ 0) (gram_det ax) using 1
  simp [Plane.det]
  ring

theorem tip_open (a : Range d (s^2)) (pos : 0 < s) (small : s ≤ 1/1000000000)
    (ax : Slide.Axes u v) (p : V2) :
    (interior (convexHull ℝ (tipAt d (s^2) p u v))).Nonempty := by
  obtain ⟨o,r,l⟩ := tip_pts a pos small ax p
  apply open_three (convex_convexHull ℝ _) o r l
  convert mul_ne_zero (show -(s/2) ≠ 0 from neg_ne_zero.mpr (by positivity)) (gram_det ax) using 1
  simp [Plane.det]
  ring

theorem compare_read (a : Range d δ) (j : ℝ) {t' : ℝ}
    (small : |t| ≤ 2*δ^2) (small' : |t'| ≤ 2*δ^2)
    (ax : Slide.Axes u v) (ay : Slide.Axes x y)
    (apart : VertexDecision.Apart (compareAt d δ j t p u v) (compareAt d δ j t' q x y))
    (extra : y = -v ∨ Universal.central p q (u+j • v) v) :
    Slide.Front p (u+j • v) v q := by
  obtain ⟨l,r,_,b⟩ := compare_pts a j small ax p
  obtain ⟨_,_,q',z⟩ := compare_pts a j small' ay q
  apply Universal.short_test (split apart (compare_open a j small ax p)
    (compare_open a j small' ay q)) l r b q'
  · convert gram_det ax using 1
    simp [Plane.det]
    ring
  rcases extra with e|e
  · left
    simpa only [e,smul_neg,sub_neg_eq_add] using z
  exact .inr e

theorem tip_read (a : Range d (s^2)) (pos : 0 < s) (small : s ≤ 1/1000000000)
    (ax : Slide.Axes u v)
    (apart : VertexDecision.Apart (tipAt d (s^2) p u v) (tipAt d (s^2) 0 (-Slide.E) (-Slide.N))) :
    Slide.Tips s p u v := by
  have ay : Slide.Axes (-Slide.E) (-Slide.N) := axes_neg axes_std
  obtain ⟨o,r,l⟩ := tip_pts a pos small ax p
  obtain ⟨z,m,n⟩ := tip_pts a pos small ay 0
  have sep := split apart (tip_open a pos small ax p) (tip_open a pos small ay 0)
  refine ⟨_,_,sep,o,z,r,l,?_,?_⟩
  · convert n using 1
    ext <;> simp [Slide.E,Slide.N]
    ring
  convert m using 1
  ext <;> simp [Slide.E,Slide.N] <;> ring

end VertexDecision.Ten.Contact
