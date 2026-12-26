import VertexDecision.Key

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare
open VertexDecision.Slide (Near Split Branches Axes Tips)

variable {p u v a b q : V2} {s h m : ℝ} {A B : Set V2} {own : Bool}

theorem Trail.pair {R : V2 → V2 → Prop} {z : V2} (xs ys : List V2)
    (H : Trail R (xs ++ p :: q :: ys) z) : R p q := by
  induction xs with
  | nil => exact H.1
  | cons x tail ih =>
    cases tail with
    | nil => exact H.2.1
    | cons y rest => exact ih H.2

theorem StrictSide.weak (side : StrictSide A a b) (point : q ∈ A) :
    0 ≤ det (b-a) (q-a) := by
  rcases side q point with rfl|rfl|e
  · simp [det]
  · simp [det,mul_comm]
  · exact e.le

theorem test_ceiling (pos : 0 < s) (sm : s ≤ 1/10000)
    (rise : |h| ≤ 1/10) (skew : |m| ≤ 1)
    (pt : q ∈ corners (station s own (.test h m))) :
    q.2 ≤ 5/2*(3+h) + m*q.1 := by
  have proof := station_strict (f := .test h m) pos sm own ⟨rise,skew⟩
  let a : V2 := (1/4,5/2*(3+h+m/10))
  let b : V2 := (-1/4,5/2*(3+h-m/10))
  have side : StrictSide (corners (station s own (.test h m))) a b := by
    apply Trail.pair (([L s] ++ stationRear s own ++ [R s]) ++ middle s (R s) a false) (middle s b (L s) false)
      (z := L s)
    simpa only [station,stationRear,front,a,b,R,L,List.append_assoc,List.cons_append,
      List.nil_append] using proof
  have w := side.weak pt
  simp only [det,Prod.fst_sub,Prod.snd_sub,a,b] at w
  linarith

private theorem peak {a b c : V2} (hi : 0 < a.1) (x : a.1 = -c.1) (y : a.2 = c.2)
    (top : b.1 = 0) (i : StrictSide A a b) (j : StrictSide A b c) (pt : q ∈ A) :
    q.2 ≤ b.2 := by
  have f := i.weak pt
  have g := j.weak pt
  simp only [det,Prod.fst_sub,Prod.snd_sub,top,←neg_eq_iff_eq_neg.mpr x,←y] at f g
  apply le_of_mul_le_mul_left _ hi
  linarith

theorem tether_ceiling (pos : 0 < s) (sm : s ≤ 1/10000)
    (pt : q ∈ corners (station s own .tether)) : q.2 ≤ 5/2*(3-s^2) := by
  have proof := station_strict (f := .tether) pos sm own trivial
  let y := 5/2*(3-s^2)
  let a : V2 := (5/4,y-5*s/4)
  let b : V2 := (0,y)
  let c : V2 := (-5/4,y-5*s/4)
  let l := bend s a b (1-delta s)
  let r := bend s b c (delta s)
  let pre := [L s] ++ stationRear s own ++ [R s] ++ middle s (R s) a false
  let post := middle s c (L s) false
  have h : Trail (StrictSide (corners (station s own .tether)))
      (pre ++ a::l::b::r::c::post) (L s) := by
    simpa only [pre,post,station,stationRear,front,tip,before,after,ite_true,a,b,c,l,r,delta,R,L,y,
      List.append_assoc,List.cons_append,List.nil_append] using proof
  have left : StrictSide (corners (station s own .tether)) l b := by
    apply Trail.pair (pre ++ [a]) (r::c::post) (z := L s)
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h
  have right : StrictSide (corners (station s own .tether)) b r := by
    apply Trail.pair (pre ++ [a,l]) (c::post) (z := L s)
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h
  refine peak ?_ ?_ ?_ rfl left right pt
  · have eq : l.1 = 5/4*delta s+5*s/4*delta s^3*(1-delta s) := by
      simp [a,b,l,bend,delta,perp]
      ring
    rw [eq]
    obtain ⟨lo,hi,_⟩ := grade_range pos sm
    have hi' : 0 < 1-delta s := by linarith
    positivity
  · simp [l,r,a,b,c,bend,perp]; ring
  · simp [l,r,a,b,c,bend,perp]; ring

def stand (p u v : V2) (h : ℝ) (z : V2) := world p u v (2*z.1/5,2*z.2/5-(3+h))

def testFace (s : ℝ) (p u v : V2) (h m : ℝ) :=
  stand p u v h '' corners (station s true (.test h m))

def tetherFace (s : ℝ) (p u v : V2) :=
  stand p u v (-(s^2)) '' corners (station s true .tether)

theorem stand_dist (p : V2) (h : ℝ) (axes : Axes u v) (x y : V2) :
    sq2 (stand p u v h x - stand p u v h y) = (2/5:ℝ)^2*sq2 (x-y) := by
  unfold stand
  rw [world_dist axes]
  simp [sq2,dot2]; ring

theorem tether_pts (s : ℝ) (p u v : V2) :
    p ∈ tetherFace s p u v ∧ p + (1/2:ℝ) • (u-s • v) ∈ tetherFace s p u v ∧
      p + (1/2:ℝ) • (-u-s • v) ∈ tetherFace s p u v := by
  let y := 5/2*(3-s^2)
  have pt (z : V2) (hz : z ∈ front s .tether) :
      z ∈ corners (station s true .tether) := by simp [corners,station,hz]
  refine ⟨⟨_,pt (0,y) (by simp [y,front,tip]),?_⟩,
    ⟨_,pt (5/4,y-5*s/4) (by simp [y,front,tip]),?_⟩,
    ⟨_,pt (-5/4,y-5*s/4) (by simp [y,front,tip]),?_⟩⟩
  · unfold stand
    rw [show ((2*(0:ℝ)/5,2*y/5-(3+ -s^2)) : V2) = 0 by
      apply Prod.ext <;> simp [y]; ring]
    simp [world,place]
  all_goals apply Prod.ext <;> simp [stand,y,world,place] <;> ring

theorem tether_open (pos : 0 < s) (p : V2) (axes : Axes u v) :
    (interior (convexHull ℝ (tetherFace s p u v))).Nonempty := by
  obtain ⟨a,b,c⟩ := tether_pts s p u v
  apply volume a b c
  convert mul_ne_zero (show -(s/2) ≠ 0 from neg_ne_zero.mpr (by positivity)) (gram_det axes) using 1
  simp [Plane.det]
  ring

def upperTip (s : ℝ) := tetherFace s 0 (-E) (-N)

theorem axes_std : Axes E N := by constructor <;> norm_num [sq2,dot2,E,N]
theorem axes_neg (axes : Axes u v) : Axes (-u) (-v) := by
  obtain ⟨a,b,c⟩ := axes
  constructor <;> simp [sq2,dot2] at * <;> linarith

theorem tips (pos : 0 < s) (axes : Axes u v)
    (apart : Apart (tetherFace s p u v) (upperTip s)) : Tips s p u v := by
  obtain ⟨i,j,k⟩ := tether_pts s p u v
  obtain ⟨a,b,c⟩ := tether_pts s 0 (-E) (-N)
  have sep := split apart (tether_open pos p axes) (tether_open pos 0 (axes_neg axes_std))
  refine ⟨_,_,sep,subset_convexHull ℝ _ i,subset_convexHull ℝ _ a,subset_convexHull ℝ _ j,
    subset_convexHull ℝ _ k,subset_convexHull ℝ _ ?_,subset_convexHull ℝ _ ?_⟩
  · unfold upperTip
    convert c using 1
    apply Prod.ext <;> simp [E,N]; ring
  · unfold upperTip
    convert b using 1
    apply Prod.ext <;> simp [E,N] <;> ring

end VertexDecision.Lock.Plate
