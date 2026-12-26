import VertexDecision.Jaw

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare

variable {s h t k x y : ℝ} {f g : V2 → V2} {p q d a b : V2} {A : Set V2}

def scaled (A : Set V2) (f : V2 → V2) (r : ℝ) :=
  ∀ x ∈ A, ∀ y ∈ A, sq2 (f x-f y) = r*sq2 (x-y)

def plank (h : ℝ) (f : V2 → V2) := f '' outline (bar h)
def endCap (t : ℝ) (g : V2 → V2) := g '' outline (pendant t)

structure Plank (h k : ℝ) (f : V2 → V2) : Prop where
  fixed : f 0 = 0
  rigid : scaled (outline (bar h)) f (10000+k^2)

structure EndCap (t : ℝ) (d : V2) (g : V2 → V2) : Prop where
  fixed : g 0 = d
  rigid : scaled (outline (pendant t)) g (1/25)

theorem Plank.length (m : Plank h k f) : sq2 (f E) = 10000+k^2 := by
  have e := m.rigid E (by simp [outline,corners,bar]) 0 (by simp [outline,corners])
  simpa [m.fixed,E,dot2,sq2] using e

private theorem rhombus {w : ℝ} (pos : 0 < w) (length : sq2 d = w)
    (i : sq2 a = w*(1/4+thin^2)) (j : sq2 b = w*(1/4+thin^2))
    (l : sq2 (a-d) = w*(1/4+thin^2)) (r : sq2 (b-d) = w*(1/4+thin^2))
    (e : sq2 (a-b) = w*(4*thin^2)) : a+b=d ∧ Plane.det a b ≠ 0 := by
  have sum : sq2 (a+b-d) = 0 := by
    simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] at i j l r e length ⊢
    linear_combination i+j+l+r-e-length
  have main : a+b = d := by
    apply sub_eq_zero.mp
    unfold sq2 dot2 at sum
    exact Prod.ext (by change (a+b-d).1 = 0; nlinarith [sq_nonneg (a+b-d).2])
      (by change (a+b-d).2 = 0; nlinarith [sq_nonneg (a+b-d).1])
  have ab : dot2 a b = w*(1/4-thin^2) := by
    simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub] at i j e ⊢
    linear_combination (i+j-e)/2
  refine ⟨main,?_⟩
  intro bad
  have gram := Plane.gram a b
  rw [bad,ab,i,j] at gram
  have nz : 0 < w^2*thin^2 := by unfold thin; positivity
  linarith

theorem Plank.corners_data (m : Plank h k f) :
    ∃ a ∈ plank h f, ∃ b ∈ plank h f, a+b=f E ∧ Plane.det a b ≠ 0 := by
  have i : lower thin ∈ outline (bar h) := by simp [outline,corners,bar]
  have j : upper thin ∈ outline (bar h) := by simp [outline,corners,bar]
  have e : E ∈ outline (bar h) := by simp [outline,corners,bar]
  have o : 0 ∈ outline (bar h) := by simp [outline,corners]
  refine ⟨_,⟨_,i,rfl⟩,_,⟨_,j,rfl⟩,rhombus (by positivity) m.length ?_ ?_ ?_ ?_ ?_⟩
  · rw [← sub_zero (f _),←m.fixed,m.rigid _ i _ o]
    congr 1
    simp [sq2,dot2,lower]; ring
  · rw [← sub_zero (f _),←m.fixed,m.rigid _ j _ o]
    congr 1
    simp [sq2,dot2,upper]; ring
  · rw [m.rigid _ i _ e]
    congr 1
    simp [sq2,dot2,E,lower]; ring
  · rw [m.rigid _ j _ e]
    congr 1
    simp [sq2,dot2,E,upper]; ring
  · rw [m.rigid _ i _ j]
    congr 1
    simp [sq2,dot2,lower,upper]; ring

private theorem middle_inside (c : Convex ℝ A) (o : 0 ∈ A) (i : a ∈ A) (j : b ∈ A)
    (e : a+b ∈ A) (nd : Plane.det a b ≠ 0) (lo : 0 < t) (hi : t < 1) :
    t • (a+b) ∈ interior A := by
  have l := c i e (sub_nonneg.mpr hi.le) lo.le (by ring)
  have r := c j e (sub_nonneg.mpr hi.le) lo.le (by ring)
  apply OpenTriangle.mem_interior c o l r
  · convert mul_ne_zero (show 1-t^2 ≠ 0 by nlinarith) nd using 1
    simp [Plane.det]
    ring
  · have pos : 0 < 1+t := by linarith
    refine ⟨t/(1+t),t/(1+t),by positivity,by positivity,?_,?_⟩
    · rw [←add_div,div_lt_iff₀ pos]; linarith
    · apply Prod.ext <;> simp <;> field_simp <;> ring

theorem Plank.diagonal (m : Plank h k f) (lo : 0 < t) (hi : t < 1) :
    t • f E ∈ interior (convexHull ℝ (plank h f)) := by
  obtain ⟨a,i,b,j,w,nd⟩ := m.corners_data
  have e : f E ∈ plank h f := ⟨_,by simp [outline,corners,bar],rfl⟩
  have o : (0:V2) ∈ plank h f := ⟨0,by simp [outline,corners],m.fixed⟩
  rw [←w] at e ⊢
  exact middle_inside (convex_convexHull ℝ _) (subset_convexHull ℝ _ o)
    (subset_convexHull ℝ _ i) (subset_convexHull ℝ _ j) (subset_convexHull ℝ _ e) nd lo hi

theorem EndCap.legs (m : EndCap t d g) :
    ∃ a b, sq2 a = 1/25 ∧ sq2 b = 1/25 ∧ dot2 a b = 0 ∧
      ∀ z, OpenTriangle d (d+a) (d+b) z → z ∈ interior (convexHull ℝ (endCap t g)) := by
  have i : E ∈ outline (pendant t) := by simp [outline,corners,pendant]
  have j : N ∈ outline (pendant t) := by simp [outline,corners,pendant]
  have o : 0 ∈ outline (pendant t) := by simp [outline,corners]
  let a := g E-d
  let b := g N-d
  have l : sq2 a = 1/25 := by
    unfold a
    rw [←m.fixed,m.rigid _ i _ o]; norm_num [sq2,dot2,E]
  have r : sq2 b = 1/25 := by
    unfold b
    rw [←m.fixed,m.rigid _ j _ o]; norm_num [sq2,dot2,N]
  have v : sq2 (a-b) = 2/25 := by
    unfold a b
    rw [sub_sub_sub_cancel_right,m.rigid _ i _ j]; norm_num [sq2,dot2,E,N]
  have u : dot2 a b = 0 := by
    simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub] at l r v ⊢
    linear_combination (l+r-v)/2
  have nd : Plane.det a b ≠ 0 := by
    intro bad
    have h := Plane.gram a b
    rw [bad,l,r,u] at h; norm_num at h
  have p : d ∈ endCap t g := ⟨_,o,m.fixed⟩
  have x : d+a ∈ endCap t g := ⟨_,i,by simp [a]⟩
  have y : d+b ∈ endCap t g := ⟨_,j,by simp [b]⟩
  refine ⟨a,b,l,r,u,fun z hz => OpenTriangle.mem_interior (convex_convexHull ℝ _)
    (subset_convexHull ℝ _ p) (subset_convexHull ℝ _ x) (subset_convexHull ℝ _ y) ?_ hz⟩
  simpa using nd

def hub (x y : ℝ) : V2 := (x,100+y)

structure Probe (s h t k x y : ℝ) (f g : V2 → V2) : Prop where
  long : Plank h k f
  cap : EndCap t (f E) g
  foot : ∀ w, Apart (plank h f) (jaw s 0 false w)
  top : ∀ w, Apart (plank h f) (jaw s (hub x y) true w)
  row : ∀ i, Apart (plank h f) (rail s i)
  free : ∀ w, Apart (endCap t g) (jaw s (hub x y) true w)

theorem Probe.read (m : Probe s h t k x y f g) : Socket.Test x y k := by
  let p := hub x y
  let l : V2 := (-x,-100-y)
  have rel : p+l = 0 := by apply Prod.ext <;> simp [p,hub,l]
  have vol : (interior (convexHull ℝ (plank h f))).Nonempty :=
    ⟨_,m.long.diagonal (t := 1/2) (by norm_num) (by norm_num)⟩
  obtain ⟨a,b,i,j,k',test⟩ := m.cap.legs
  refine ⟨f E,a,b,m.long.length,i,j,k',?_,?_⟩
  · intro r lo hi
    have d := m.long.diagonal lo hi
    refine ⟨jaws_exclude s 0 false vol m.foot (by simpa using d),beam_exclude s vol m.row d,
      jaws_exclude s p true vol m.top ?_⟩
    change p+(l+r • f E) ∈ _
    rwa [←add_assoc,rel,zero_add]
  · intro z e
    have q : p+z ∈ interior (convexHull ℝ (endCap t g)) := by
      apply test
      obtain ⟨u,v,r₁,r₂,r₃,rfl⟩ := e
      refine ⟨u,v,r₁,r₂,r₃,?_⟩
      simp only [add_sub_cancel_left]
      rw [←add_assoc,←add_assoc]
      change p+(l+f E)+_+_ = _
      rw [←add_assoc,rel,zero_add]
    exact jaws_exclude s p true ⟨_,q⟩ m.free q

theorem Probe.equation (m : Probe s h t k x y f g)
    (hx : |x| ≤ 1/10000000) (hy : |y| ≤ 1/10000) (hk : |k| ≤ 1/1000) :
    x^2+(100+y)^2 = 10000+k^2 := (Socket.test_iff hx hy hk).mp m.read

end VertexDecision.Lock.Plate
