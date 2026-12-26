import VertexDecision.TenEndAll
import VertexDecision.TenShapeBox

noncomputable section
namespace VertexDecision.Ten.Contact
open Flare End

variable {d δ j t s : ℝ} {S : Set V2}

theorem inner_triangle {a b c z : V2} (cv : Convex ℝ S)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (i : 0 < Plane.det (z-a) (c-a))
    (j : 0 < Plane.det (b-a) (z-a))
    (l : 0 < Plane.det (b-z) (c-z)) : z ∈ interior S := by
  have A : Continuous (fun w => Plane.det (w-a) (c-a)) := by unfold Plane.det; fun_prop
  have B : Continuous (fun w => Plane.det (b-a) (w-a)) := by unfold Plane.det; fun_prop
  have C : Continuous (fun w => Plane.det (b-w) (c-w)) := by unfold Plane.det; fun_prop
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(A.tendsto z).eventually (lt_mem_nhds i),
    (B.tendsto z).eventually (lt_mem_nhds j),(C.tendsto z).eventually (lt_mem_nhds l)] with w r u v
  exact Shape.triangle cv ha hb hc r u v

def compareSet (d δ j t : ℝ) := body (comparisonPlate d δ j t)

def tipPlate (d δ : ℝ) := shape d δ (tether d δ) pointed

def tipSet (d δ : ℝ) := body (tipPlate d δ)

theorem comparison_marks (d δ j t : ℝ) :
    let P := comparisonPlate d δ j t
    P 2 = 0 ∧ P 6 = (1/10,23/8+t+j/10) ∧ P 7 = (-1/10,23/8+t-j/10) := by
  simp only [comparisonPlate,shape,expand,comparison,flat,frac,at_zero]
  simp [Prod.ext_iff]

theorem comparison_axis (d δ j t : ℝ) {y : ℝ} (low : 0 < y) (high : y < 23/8+t) :
    ((0,y):V2) ∈ interior (compareSet d δ j t) := by
  let P := comparisonPlate d δ j t
  obtain ⟨a,b,c⟩ := comparison_marks d δ j t
  have u := inside P 2
  have v := inside P 6
  have w := inside P 7
  rw [show P 2 = 0 from a] at u
  rw [show P 6 = _ from b] at v
  rw [show P 7 = _ from c] at w
  apply inner_triangle (convex_convexHull ℝ _) u v w <;>
    norm_num [Plane.det] <;> linarith only [low,high]

theorem comparison_controls (a : Range d δ) (j : ℝ) (small : |t| ≤ 2*δ^2) :
    ((-1/10,23/8+t-j/10):V2) ∈ compareSet d δ j t ∧
    ((1/10,23/8+t+j/10):V2) ∈ compareSet d δ j t ∧
    ((0,23/8+t):V2) ∈ compareSet d δ j t ∧
    ((0,23/8+t-2):V2) ∈ interior (compareSet d δ j t) := by
  have bound : δ^2 ≤ 1/1000000 := by nlinarith only [a.low,a.top]
  let P := comparisonPlate d δ j t
  have w := inside P 7
  have v := inside P 6
  obtain ⟨_,u,z⟩ := comparison_marks d δ j t
  rw [show P 6 = _ from u] at v
  rw [show P 7 = _ from z] at w
  refine ⟨w,v,?_,comparison_axis _ _ _ _ (by linarith only [(abs_le.mp small).1,bound]) (by linarith)⟩
  have eq : ((0,23/8+t):V2) = (1/2:ℝ) • ((-1/10,23/8+t-j/10):V2) +
      (1/2:ℝ) • ((1/10,23/8+t+j/10):V2) := by
    ext <;> norm_num
    ring
  rw [eq]
  exact convex_convexHull ℝ _ w v (by norm_num) (by norm_num) (by norm_num)

theorem tether_marks (d δ : ℝ) :
    let P := tipPlate d δ
    P 0 = (-3/4,237/400*d) ∧ P 2 = 0 ∧ P 3 = (3/4,33/80*d) ∧
    P 5 = (1/2,23/8-δ-δ/20) ∧ P 6 = (0,23/8-δ) ∧ P 7 = (-1/2,23/8-δ-δ/20) := by
  simp only [tipPlate,shape,expand,pointed,tether,front,frac,at_zero]
  simp [Prod.ext_iff]

theorem tether_flanks (a : Range d δ) {h : ℝ} (low : δ/20 < h) (high : h ≤ 2) :
    ((1/2,23/8-δ-h):V2) ∈ interior (tipSet d δ) ∧
    ((-1/2,23/8-δ-h):V2) ∈ interior (tipSet d δ) := by
  obtain ⟨l,o,r,u,_,v⟩ := tether_marks d δ
  have l' := inside (tipPlate d δ) 0
  have o' := inside (tipPlate d δ) 2
  have r' := inside (tipPlate d δ) 3
  have u' := inside (tipPlate d δ) 5
  have v' := inside (tipPlate d δ) 7
  rw [l] at l'
  rw [o] at o'
  rw [r] at r'
  rw [u] at u'
  rw [v] at v'
  constructor
  · apply inner_triangle (convex_convexHull ℝ _) o' r' u' <;>
      norm_num [Plane.det] <;> linarith only [a.small,a.low,a.top,low,high]
  apply inner_triangle (convex_convexHull ℝ _) o' v' l' <;>
    norm_num [Plane.det] <;> linarith only [a.small,a.low,a.top,low,high]

theorem tether_controls (a : Range d (s^2)) (pos : 0 < s) (small : s ≤ 1/1000000000) :
    ((0,23/8-s^2):V2) ∈ tipSet d (s^2) ∧
    ((1/2,23/8-s^2-s/2):V2) ∈ interior (tipSet d (s^2)) ∧
    ((-1/2,23/8-s^2-s/2):V2) ∈ interior (tipSet d (s^2)) := by
  have w := inside (tipPlate d (s^2)) 6
  rw [(tether_marks d (s^2)).2.2.2.2.1] at w
  exact ⟨w,tether_flanks a (by nlinarith) (by linarith)⟩

end VertexDecision.Ten.Contact
