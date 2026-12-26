import VertexDecision.UniversalDeviceRoof

noncomputable section
namespace VertexDecision.Universal.Device
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (rate read unit LeadsOf Address Leads Parts Member)
open Wire (Sheet Frame route)
open Ten.World (Pose)
open Lock.Plate (Perimeter)
open scoped Classical
set_option synthInstance.maxSize 16384

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u} {p : Address Q}
    {l : LeadsOf u h Q} {i : Fin 8} {z : Slot} {t : Build.Test} {L : ℚ} {x : XY}

open Ten.End Ten.Contact
variable {d r δ j k : ℝ} {N : ℕ} [NeZero N] {P : Fin N → V2}

theorem Foot.covers (big : 40000 ≤ r) (f : Foot (1/r) P)
    (w : (P 0).1 ≤ -9/40) (z : 9/40 ≤ (P 3).1)
    {b : ℝ} (u : 1/5 < b) (high : ((0,b):V2) ∈ convexHull ℝ (Set.range P)) (T : Pose) (p : V2) :
    Cover r T p (embed T p 1 '' Set.range P) := by
  have pos : 0 < r := by linarith
  let S := convexHull ℝ (Set.range P)
  have cv : Convex ℝ S := convex_convexHull _ _
  have l : P 0 ∈ S := subset_convexHull _ _ (Set.mem_range_self _)
  have m : P 1 ∈ S := subset_convexHull _ _ (Set.mem_range_self _)
  have n : P 2 ∈ S := subset_convexHull _ _ (Set.mem_range_self _)
  have t : P 3 ∈ S := subset_convexHull _ _ (Set.mem_range_self _)
  rw [f.knee] at m
  rw [f.pin] at n
  have map {x : V2} (h : x ∈ S) : embed T p 1 x ∈ convexHull ℝ (embed T p 1 '' Set.range P) :=
    convexHull_min (t:={z | embed T p 1 z ∈ convexHull ℝ (embed T p 1 '' Set.range P)})
      (fun y hy => subset_convexHull _ _ (Set.mem_image_of_mem (embed T p 1) hy))
      (Fabric.pull (convex_convexHull _ _) _ _ _) h
  have left : ((-9/40,117/800*(1/r)):V2) ∈ S := by
    let y := -(P 0).1-3/20
    have py : 0 < y := by unfold y; linarith
    have q := cv l m (show 0 ≤ (3/40)/y by positivity)
      (show 0 ≤ (y-3/40)/y by apply div_nonneg _ py.le; unfold y; linarith)
      (by field_simp; ring)
    convert q using 1
    ext <;> simp [f.outer] <;> field_simp <;> unfold y <;> ring
  have right : ((9/40,99/800*(1/r)):V2) ∈ S := by
    have py := f.last
    have q := cv t n (show 0 ≤ (9/40)/(P 3).1 by positivity)
      (show 0 ≤ ((P 3).1-9/40)/(P 3).1 by apply div_nonneg _ py.le; linarith)
      (by field_simp; ring)
    convert q using 1
    ext <;> simp [f.edge] <;> field_simp
    ring
  have top : ((0,1/5):V2) ∈ S := Fabric.vertical cv (x:=0) (a:=0) n high (by norm_num) u
  refine ⟨⟨?_,?_,?_,?_,?_⟩,f.roof big T p⟩
  all_goals rw [Set.mem_preimage]
  · convert map left using 1
    ext <;> simp [embed,Fabric.factor,Lock.place] <;> field_simp <;> ring
  · convert map m using 1
    ext <;> simp [embed,Fabric.factor,Lock.place] <;> field_simp <;> ring
  · simpa [embed,Lock.place] using map n
  · convert map right using 1
    ext <;> simp [embed,Fabric.factor,Lock.place] <;> field_simp <;> ring
  convert map top using 1
  ext <;> simp [embed,Fabric.factor,Lock.place] <;> field_simp <;> ring

theorem wide (s : Strict P) (x : (1:Fin N)+1=2) (y : (2:Fin N)+1=3)
    (foot : P 0 = (-3/4,237/400*d) ∧ P 1 = (-3/20,33/400*d) ∧
    P 2 = 0 ∧ P 3 = (3/4,33/80*d)) :
    Foot d P ∧ (P 0).1 ≤ -9/40 ∧ 9/40 ≤ (P 3).1 := by
  obtain ⟨l,m,n,v⟩ := foot
  refine ⟨⟨s,x,y,?_,?_,m,n,?_,?_⟩,?_,?_⟩ <;> norm_num [l,v] <;> ring

theorem check_cover (big : 40000 ≤ r) (a : Range (1/r) δ) (slope : |j| ≤ 1)
    (small : |k| ≤ 2*δ^2) (T : Pose) (p : V2) :
    Cover r T p (embed T p 1 '' Set.range (comparisonPlate (1/r) δ j k)) := by
  obtain ⟨f,w,z⟩ := wide (comparison_certified a slope small).strict
    (by decide) (by decide) (PhysicalCheck.foot _ _ _ _)
  have low := (abs_le.mp small).1
  have sq : δ^2 ≤ 1/1000000 := by nlinarith only [a.low,a.top]
  exact f.covers big w z (b:=1) (by norm_num)
    (interior_subset (comparison_axis _ _ _ _ (by norm_num) (by linarith))) T p

theorem tip_cover (big : 40000 ≤ r) (a : Range (1/r) δ) (T : Pose) (p : V2) :
    Cover r T p (embed T p 1 '' Set.range (tipPlate (1/r) δ)) := by
  obtain ⟨l,q,v,_,u,_⟩ := tether_marks (1/r) δ
  have m : tipPlate (1/r) δ 1 = (-3/20,33/400*(1/r)) := by
    simp only [tipPlate,shape,Ten.End.expand,pointed,Ten.End.tether,Ten.End.front,Ten.End.frac,Ten.End.at_zero]
  obtain ⟨f,w,z⟩ := wide (show Strict (tipPlate (1/r) δ) from (pointed_strict a).1)
    (by decide) (by decide) ⟨l,m,q,v⟩
  exact f.covers big w z (b:=23/8-δ) (by linarith only [a.top])
    (subset_convexHull _ _ ⟨6,u⟩) T p

end VertexDecision.Universal.Device
