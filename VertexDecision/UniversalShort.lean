import VertexDecision.UniversalBody

noncomputable section
namespace VertexDecision.Universal
open Flare Slide

variable {A B : Set V2} {u v p q n : V2}

def central (p q u v : V2) : Prop :=
  ∃ x y : ℝ, |x| ≤ 1/20 ∧ |y| ≤ 1/20 ∧ q = p + x • u + y • v

theorem short_test (h : Split A B)
    (l : p-(1/10:ℝ) • u ∈ A) (r : p+(1/10:ℝ) • u ∈ A) (b : p-(2:ℝ) • v ∈ A)
    (m : q ∈ B) (e : Plane.det u v ≠ 0) (k : q+(2:ℝ) • v ∈ B ∨ central p q u v) :
    Front p u v q := by
  obtain ⟨n,w,g⟩ := h.normal
  have a := g _ l q m
  have c := g _ r q m
  have f := g _ b q m
  have d : dot2 n (p-(3:ℝ) • v) ≤ dot2 n q := by
    rcases k with t|⟨x,y,hx,hy,eq⟩
    · have j := g _ b _ t
      simp [dot2] at j f ⊢
      linarith only [j,f]
    have left : 1/10*|dot2 n u| ≤ dot2 n q - dot2 n p := by
      rw [← abs_of_nonneg (show 0 ≤ (1/10:ℝ) by norm_num),← abs_mul,abs_le]
      simp [dot2] at a c ⊢
      constructor <;> linarith only [a,c]
    have step : dot2 n q - dot2 n p = x*dot2 n u + y*dot2 n v := by
      rw [eq]
      simp [dot2]
      ring
    have X : x*dot2 n u ≤ 1/20*|dot2 n u| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))
    have rise : 0 ≤ dot2 n v := by
      by_contra! bad
      have Y := mul_le_mul_of_nonpos_right (abs_le.mp hy).1 bad.le
      have low : -2*dot2 n v ≤ dot2 n q - dot2 n p := by
        simp [dot2] at f ⊢
        linarith only [f]
      linarith only [X,Y,left,step,low,bad]
    simp [dot2] at rise f ⊢
    linarith only [rise,f]
  let z : V2 := (-n.2,n.1)
  have nz : n ≠ 0 := by intro j; simp [j,sq2,dot2] at w
  have sep : Split (triangle (p-(1/10:ℝ) • u) (p+(1/10:ℝ) • u) (p-(3:ℝ) • v))
      (triangle q (q+n+z) (q+n-z)) := by
    refine tri_split (t:=dot2 n q) nz ?_ ?_ a c d le_rfl ?_ ?_
    · convert mul_ne_zero (by norm_num : (-3/5:ℝ) ≠ 0) e using 1
      simp [Plane.det]; ring
    · apply ne_of_lt
      simp [Plane.det,z,sq2,dot2] at w ⊢
      linarith only [w]
    all_goals simp [z,sq2,dot2] at w ⊢; linarith only [w]
  exact ⟨_,_,sep,subset_convexHull ℝ _ (by simp),subset_convexHull ℝ _ (by simp),
    subset_convexHull ℝ _ (by simp),subset_convexHull ℝ _ (by simp)⟩

theorem central.cardinal (c : Near (1/20) (q-p))
    (dir : (u = E ∧ v = N) ∨ (u = N ∧ v = E)) :
    central p q u v ∧ central p q u (-v) := by
  rcases dir with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨⟨_,_,c.1,c.2,by apply Prod.ext <;> simp [E,N]⟩,
      ⟨_, -((q-p).2),c.1,by rw [abs_neg]; exact c.2,by apply Prod.ext <;> simp [E,N]⟩⟩
  exact ⟨⟨_,_,c.2,c.1,by apply Prod.ext <;> simp [E,N]⟩,
    ⟨_, -((q-p).1),c.2,by rw [abs_neg]; exact c.1,by apply Prod.ext <;> simp [E,N]⟩⟩

end VertexDecision.Universal
