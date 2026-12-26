import VertexDecision.Heights

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare
open VertexDecision.Slide (Axes Near)

variable {p q u v a b T W n : V2} {s m h x y : ℝ} {A B : Set V2}

theorem test_pts (s : ℝ) (p u v : V2) (h m : ℝ) :
    p-(1/10:ℝ) • (u+m • v) ∈ testFace s p u v h m ∧
    p+(1/10:ℝ) • (u+m • v) ∈ testFace s p u v h m ∧
    p-(3+h) • v ∈ testFace s p u v h m := by
  have pt (z : V2) (hz : z ∈ front s (.test h m)) :
      z ∈ corners (station s true (.test h m)) := by simp [corners,station,hz]
  have origin : (0:V2) ∈ corners (station s true (.test h m)) :=
    station_contains _ _ _ (by simp [reference])
  refine ⟨⟨_,pt (-1/4,5/2*(3+h-m/10)) (by simp [front]),?_⟩,
    ⟨_,pt (1/4,5/2*(3+h+m/10)) (by simp [front]),?_⟩,⟨_,origin,?_⟩⟩
  all_goals apply Prod.ext <;> simp [stand,world,place] <;> ring

theorem test_open (s : ℝ) (p : V2) (axes : Axes u v) (rise : |h| ≤ 1/10) (m : ℝ) :
    (interior (convexHull ℝ (testFace s p u v h m))).Nonempty := by
  obtain ⟨a,b,c⟩ := test_pts s p u v h m
  apply volume a b c
  convert mul_ne_zero (show -(3+h)/5 ≠ 0 by linarith [(abs_le.mp rise).1]) (gram_det axes) using 1
  simp [Plane.det]
  ring

def facing (s : ℝ) (p u v q a b : V2) (h m : ℝ) :=
  Apart (testFace s p u v 0 m) (testFace s q (-a) (-b) h m)

theorem facing.read (contact : facing s p u v q a b h m) (fixed : Axes u v) (moving : Axes a b)
    (rise : |h| ≤ 1/10) : Slide.Front p (u+m • v) v q := by
  obtain ⟨l,r,d⟩ := test_pts s p u v 0 m
  rw [add_zero] at d
  obtain ⟨i,j,_⟩ := test_pts s q (-a) (-b) h m
  exact Slide.front_of_pair (split contact (test_open s p fixed (by norm_num) m)
      (test_open s q (axes_neg moving) rise m))
    (subset_convexHull ℝ _ l) (subset_convexHull ℝ _ r) (subset_convexHull ℝ _ d)
    (subset_convexHull ℝ _ i) (subset_convexHull ℝ _ j)
    (by apply Prod.ext <;> simp <;> ring)

theorem swap_front (front : Slide.Front p (-u) v q) : Slide.Front p u v q := by
  obtain ⟨⟨A,B,k,i,j,d,l⟩⟩ := front
  exact ⟨A,B,k,by simpa [sub_eq_add_neg] using j,by simpa using i,d,l⟩

theorem test_support (pos : 0 < s) (sm : s ≤ 1/10000)
    (rise : |h| ≤ 1/10) (skew : |m| ≤ 1) (along : dot2 n u = -m) (into : dot2 n v = 1)
    (point : a ∈ testFace s p u v h m) : dot2 n a ≤ dot2 n p := by
  obtain ⟨z,hz,rfl⟩ := point
  have eq : dot2 n (stand p u v h z) =
      dot2 n p + (2*z.1/5)*dot2 n u + (2*z.2/5-(3+h))*dot2 n v := by
    simp [stand,world,place,dot2]
    ring
  rw [eq,along,into]
  linarith [test_ceiling pos sm rise skew hz]

theorem facing.create (pos : 0 < s) (sm : s ≤ 1/10000) (fixed : Axes u v)
    (rise : |h| ≤ 1/10) (skew : |m| ≤ 1)
    (gap : dot2 (v-m • u) p ≤ dot2 (v-m • u) q) : facing s p u v q u v h m := by
  obtain ⟨i,j,k⟩ := fixed
  have tangent : dot2 (v-m • u) u = -m := by
    simp [dot2,sq2] at i k ⊢
    linear_combination k - m*i
  have normal : dot2 (v-m • u) v = 1 := by
    simp [dot2,sq2] at j k ⊢
    linear_combination j - m*k
  refine .inr (.inr ⟨_,dot2 (v-m • u) p,?_,
    fun _ hx => test_support pos sm (by norm_num) skew tangent normal hx,?_⟩)
  · intro h
    rw [h] at normal
    simp [dot2] at normal
  · intro z hz
    have bound := test_support (n := -(v-m • u)) pos sm rise skew
      (by simp [dot2] at tangent ⊢; linarith) (by simp [dot2] at normal ⊢; linarith) hz
    exact gap.trans (by simp [dot2] at bound ⊢; linarith)

theorem facing_iff (pos : 0 < s) (sm : s ≤ 1/10000) (fixed : Axes u v)
    (rise : |h| ≤ 1/10) (skew : |m| ≤ 1)
    (loc : q = p + x • (u + m • v) + y • v) (small : |x| ≤ 1/20) (near : -1 ≤ y) :
    facing s p u v q u v h m ↔ 0 ≤ y := by
  constructor
  · intro f
    apply (f.read fixed fixed rise).side _ loc small near
    rw [show Plane.det (u + m • v) v = Plane.det u v by simp [Plane.det]; ring]
    exact gram_det fixed
  · intro gap
    apply facing.create pos sm fixed rise skew
    have d : dot2 (v-m • u) q - dot2 (v-m • u) p = y := by
      obtain ⟨i,j,k⟩ := fixed
      rw [loc]
      simp [dot2,sq2] at i j k ⊢
      linear_combination -x*m*i + (x*m+y)*j + (x-m*(x*m+y))*k
    linarith

end VertexDecision.Lock.Plate
