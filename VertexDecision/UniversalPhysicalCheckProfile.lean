import VertexDecision.UniversalPhysicalCheckLead
import VertexDecision.UniversalFabricLink
import VertexDecision.UniversalReadBuild

noncomputable section
namespace VertexDecision.Universal.PhysicalCheck
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (rate read unit)
open Ten Ten.Contact Ten.End
open Ten.World (Pose)
open PhysicalHinge (cycle occurs ten shift shift_view Direct shift_direct)
open UniversalWrite (Spread)

variable {d δ s j k ε : ℝ} {p q v w : V2} {u : ℤ} {z : Slot} {i : Fin 8}
    {t : Build.Test} {m n : ℕ} {Q : Fin m → Equation (Fin n)}

variable {D : Design Q (rate u)}
open UniversalWrite (Stage Arm)
open VertexDecision.Universal.Lattice (LeadsOf)
open scoped Classical

variable {L : ℝ}

theorem foot (d δ j k : ℝ) :
    let P := comparisonPlate d δ j k
    P 0 = (-3/4,237/400*d) ∧ P 1 = (-3/20,33/400*d) ∧
    P 2 = 0 ∧ P 3 = (3/4,33/80*d) := by
  simp only [comparisonPlate,shape,End.expand,comparison,flat,End.frac,End.at_zero]
  simp [Prod.ext_iff]

theorem floor_side (a : Range d δ) (slope : |j| ≤ 1) (small : |k| ≤ 2*δ^2) (i : Fin 10)
    (ne : i ≠ 2) : 0 < (comparisonPlate d δ j k i).2 := by
  obtain ⟨_,v,q,w⟩ := foot d δ j k
  by_cases l : 1 = i
  · subst i; rw [v]; exact mul_pos (by norm_num) a.pos
  by_cases r : 3 = i
  · subst i; rw [w]; exact mul_pos (by norm_num) a.pos
  have strict := (comparison_certified a slope small).strict
  have x := strict.turns 1 i l (show (1:Fin 10)+1 ≠ i from Ne.symm ne)
  have y := strict.turns 2 i (Ne.symm ne) (show (2:Fin 10)+1 ≠ i from r)
  rw [show (1:Fin 10)+1=2 by decide,v,q] at x
  rw [show (2:Fin 10)+1=3 by decide,q,w] at y
  simp only [Plane.det,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero] at x y
  linarith only [x,y]

theorem support_height (T : Pose) (p : V2) (r : ℝ) (x : V2) :
    dot2 T.v (embed T p r x) = dot2 T.v p + r*x.2 := by
  have e := T.axes.perp
  have h := T.axes.second
  simp [sq2,dot2,embed,Lock.place] at e h ⊢
  linear_combination r*x.1*e + r*x.2*h

theorem at_end (a : Range d δ) (slope : |j| ≤ 1) (small : |k| ≤ 2*δ^2)
    (T : Pose) (p : V2) :
    peak (-T.v) p (embed T p 1 '' Set.range (comparisonPlate d δ j k)) := by
  refine ⟨⟨_,Set.mem_range_self 2,?_⟩,?_⟩
  · rw [(foot _ _ _ _).2.2.1]
    simp [embed,Lock.place]
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  by_cases e : i = 2
  · left
    rw [e,(foot _ _ _ _).2.2.1]
    simp [embed,Lock.place]
  right
  have v (x : V2) : dot2 (-T.v) x = -(dot2 T.v x) := by simp [dot2]; ring
  rw [v,v,support_height]
  linarith only [floor_side a slope small _ e]

theorem receives (a : Range (1/L) δ) (small : |k| ≤ 2*δ^2)
    (T : Pose) (p : V2) (j : ℝ) :
    Ten.World.Receiver ((embed T p (Fabric.factor L)) ⁻¹'
      convexHull ℝ (embed T p 1 '' Set.range (comparisonPlate (1/L) δ j k))) L := by
  let P := comparisonPlate (1/L) δ j k
  let S := convexHull ℝ (embed T p 1 '' Set.range P)
  have cv := Fabric.pull (convex_convexHull ℝ (embed T p 1 '' Set.range P)) T p 1
  have base (i : Fin 10) : embed T p 1 (P i) ∈ S :=
    subset_convexHull _ _ (Set.mem_image_of_mem _ (Set.mem_range_self i))
  obtain ⟨f,g,h,i⟩ := foot (1/L) δ j k
  have l := base 0
  have m := base 1
  have n := base 2
  have r := base 3
  rw [show P 0 = _ from f] at l
  rw [show P 1 = _ from g] at m
  rw [show P 2 = _ from h] at n
  rw [show P 3 = _ from i] at r
  have pos : 0 < L := one_div_pos.mp a.pos
  have small' : δ^2 ≤ 1/1000000 := by nlinarith only [a.low,a.top]
  have high : embed T p 1 ((0,1/5):V2) ∈ S :=
    convexHull_min (s:=Set.range P) (t:={z | embed T p 1 z ∈ S}) (fun x hx =>
      subset_convexHull ℝ _ (Set.mem_image_of_mem (embed T p 1) hx)) cv
        (interior_subset (comparison_axis (y:=1/5) _ _ _ _ (by norm_num) (by linarith only [(abs_le.mp small).1,small'])))
  constructor
  · have w := cv l m (show (0:ℝ) ≤ 1/4 by norm_num) (show (0:ℝ) ≤ 3/4 by norm_num) (by norm_num)
    change embed T p (Fabric.factor L) _ ∈ S
    change embed T p 1 _ ∈ S at w
    convert w using 1
    ext <;> simp [embed,Fabric.factor,Lock.place] <;> field_simp <;> ring
  · change embed T p (Fabric.factor L) _ ∈ S
    convert m using 1
    ext <;> simp [embed,Fabric.factor,Lock.place] <;> field_simp <;> ring
  · change embed T p (Fabric.factor L) _ ∈ S
    simpa [embed,Lock.place] using n
  · have w := cv r n (show (0:ℝ) ≤ 2/5 by norm_num) (show (0:ℝ) ≤ 3/5 by norm_num) (by norm_num)
    change embed T p 1 _ ∈ S at w
    change embed T p (Fabric.factor L) _ ∈ S
    convert w using 1
    ext <;> simp [embed,Fabric.factor,Lock.place] <;> field_simp <;> ring
  change embed T p (Fabric.factor L) _ ∈ S
  convert high using 1
  ext <;> simp [embed,Fabric.factor,Lock.place] <;> field_simp <;> ring

end VertexDecision.Universal.PhysicalCheck
