import VertexDecision.Sensors

noncomputable section
namespace VertexDecision.Slide
open Flare

def triangle (a b c : V2) := convexHull ℝ ({a,b,c} : Set V2)

theorem tri_open {a b c : V2} (h : Plane.det (b-a) (c-a) ≠ 0) :
    (interior (triangle a b c)).Nonempty := by
  have e (x) (m : x ∈ ({a,b,c} : Set V2)) : x ∈ triangle a b c := subset_convexHull ℝ _ m
  exact ⟨_,OpenTriangle.mem_interior (convex_convexHull ℝ _)
    (e a (by simp)) (e b (by simp)) (e c (by simp)) h
      ⟨1/3,1/3,by norm_num,by norm_num,by norm_num,rfl⟩⟩

theorem tri_split {a b c d e f n : V2} {t : ℝ} (nz : n ≠ 0)
    (h : Plane.det (b-a) (c-a) ≠ 0) (k : Plane.det (e-d) (f-d) ≠ 0)
    (A : dot2 n a ≤ t) (B : dot2 n b ≤ t) (C : dot2 n c ≤ t)
    (D : t ≤ dot2 n d) (E : t ≤ dot2 n e) (F : t ≤ dot2 n f) :
    Split (triangle a b c) (triangle d e f) := by
  refine ⟨convex_convexHull _ _,convex_convexHull _ _,tri_open h,tri_open k,
    (separation_iff _ _).mpr (.inr (.inr ⟨n,t,nz,?_,?_⟩))⟩
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro x (rfl|rfl|rfl) <;> assumption
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro x (rfl|rfl|rfl) <;> assumption

theorem constructFront {p q u v n : V2} (nz : n ≠ 0) (indep : Plane.det u v ≠ 0)
    (tangent : dot2 n u = 0) (normal : 0 ≤ dot2 n v) (gap : dot2 n p ≤ dot2 n q) :
    Front p u v q := by
  have dis : Split (triangle (p-(1/10:ℝ) • u) (p+(1/10:ℝ) • u) (p-(3:ℝ) • v))
      (triangle q (q+v+u) (q+v-u)) := by
    apply tri_split (t := dot2 n p) nz
    · convert mul_ne_zero (by norm_num : (-3/5:ℝ) ≠ 0) indep using 1
      simp [Plane.det]; ring
    · convert mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) indep using 1
      simp [Plane.det]; ring
    all_goals
      simp only [dot2, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd,smul_eq_mul] at tangent normal gap ⊢
      linarith
  refine ⟨_,_,dis,?_,?_,?_,?_⟩ <;> exact subset_convexHull ℝ _ (by simp)

variable {s : ℝ} {p : V2}

theorem tips_standard (h : 0 < s) (hp : p.2 ≤ 0) : Tips s p E N := by
  let u : V2 := p+(1/2:ℝ) • (E-s • N)
  let v : V2 := p+(1/2:ℝ) • (-E-s • N)
  have d : Split (triangle p u v) (triangle 0 (1/2,s/2) (-1/2,s/2)) := by
    apply tri_split (t := 0) (n := N) (by simp [N])
    all_goals simp [u,v,E,N,Plane.det,dot2]
    all_goals linarith
  refine ⟨_,_,d,?_,?_,?_,?_,?_,?_⟩ <;> exact subset_convexHull ℝ _ (by simp [u,v])

theorem key_standard (hp : p.1 ≤ 1) : Branches s p E N := by
  let A : Set V2 := {x | 0 ≤ x.1}
  let B : Set V2 := {x | x.1 ≤ 0}
  have a {x : V2} (h : 0 < x.1) : x ∈ interior A :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      ((show IsOpen {z : V2 | (0:ℝ) < z.1} from isOpen_lt continuous_const continuous_fst).mem_nhds h) (fun z e => (show (0:ℝ) < z.1 from e).le))
  have b {x : V2} (h : x.1 < 0) : x ∈ interior B :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      ((show IsOpen {z : V2 | z.1 < (0:ℝ)} from isOpen_lt continuous_fst continuous_const).mem_nhds h) (fun z e => (show z.1 < (0:ℝ) from e).le))
  have ca : Convex ℝ A := by
    intro x hx y hy i j hi hj _
    change 0 ≤ i*x.1+j*y.1
    exact add_nonneg (mul_nonneg hi hx) (mul_nonneg hj hy)
  have cb : Convex ℝ B := by
    intro x hx y hy i j hi hj _
    change i*x.1+j*y.1 ≤ 0
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hi hx) (mul_nonpos_of_nonneg_of_nonpos hj hy)
  have dis : Disjoint (interior A) (interior B) := by
    rw [← ca.convexHull_eq,← cb.convexHull_eq]
    apply (separation_iff _ _).mpr
    refine .inr (.inr ⟨-E,0,by simp [E],?_,?_⟩)
    · intro x hx; simpa [dot2,E] using (show 0 ≤ x.1 from hx)
    · intro x hx; simpa [dot2,E] using (show x.1 ≤ 0 from hx)
  refine ⟨_,_,⟨ca,cb,⟨(1,0),a (by norm_num)⟩,⟨(-1,0),b (by norm_num)⟩,dis⟩,?_,?_⟩
  · intro q y
    have r := (abs_le.mp y.1).1
    simp only [Prod.fst_sub] at r
    exact a (by linarith)
  · simp [B,E,N]; linarith

theorem standard (hs : 0 < s) (tiny : s ≤ 1/10000)
    (hx : |p.1| ≤ s^2/100) (hy : |p.2+2*s^2| ≤ s^2/100) : Tether s p E N := by
  obtain ⟨b,u,v,_⟩ := bend_exists (by positivity) hx hy
  rw [← pow_mul] at u v
  exact ⟨hs,tiny,⟨by norm_num [E,dot2,sq2],by norm_num [N,dot2,sq2],
    by norm_num [E,N,dot2]⟩, tips_standard hs (by nlinarith [(abs_le.mp hy).2]),
    key_standard (by nlinarith [(abs_le.mp hx).2]),b,u,v⟩

end VertexDecision.Slide
