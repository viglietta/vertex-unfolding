import VertexDecision.TenShape

noncomputable section
namespace VertexDecision.Ten.End
open Flare

variable {n m : ℕ} [NeZero n] [NeZero m] {f : Fin n → V2} {h t u r : ℝ}

def bend (h : ℝ) (a b : V2) (t : ℝ) : V2 :=
  (a.1+t*(b.1-a.1)+h*t*(1-t)*(b.2-a.2),
   a.2+t*(b.2-a.2)-h*t*(1-t)*(b.1-a.1))

def ray (h : ℝ) (a b : V2) (t u : ℝ) : V2 :=
  (b.1-a.1+h*(1-t-u)*(b.2-a.2), b.2-a.2-h*(1-t-u)*(b.1-a.1))

def Tight (a : V2) := |a.1| ≤ 3 ∧ |a.2| ≤ 3

structure Base (h : ℝ) (f : Fin n → V2) : Prop where
  pos : 0 < h
  hi : h ≤ 1
  box : ∀ i, Tight (f i)
  support : ∀ i j, i ≠ j → i+1 ≠ j →
    500*h < Plane.det (f (i+1)-f i) (f j-f i)

theorem at_zero (h : ℝ) (a b : V2) : bend h a b 0 = a := by simp [bend]

theorem at_one (h : ℝ) (a b : V2) : bend h a b 1 = b := by simp [bend]

theorem along (h t u : ℝ) (a b x : V2) :
    Plane.det (bend h a b u-bend h a b t) (x-bend h a b t) =
    (u-t)*Plane.det (ray h a b t u) (x-bend h a b t) := by
  simp only [Plane.det,bend,ray,Prod.fst_sub,Prod.snd_sub]
  ring

theorem local_det (h t u r : ℝ) (a b : V2) :
    Plane.det (ray h a b t u) (bend h a b r-bend h a b t) =
    h*((r-t)*(r-u))*sq2 (b-a) := by
  simp only [Plane.det,bend,ray,Prod.fst_sub,Prod.snd_sub,sq2,dot2]
  ring

theorem shift (h t u : ℝ) (a b x : V2) :
    Plane.det (ray h a b t u) (x-bend h a b t) =
    Plane.det (b-a) (x-a) + h*((1-t-u)*dot2 (b-a) (x-a)) + h*t*u*sq2 (b-a) := by
  simp only [Plane.det,bend,ray,Prod.fst_sub,Prod.snd_sub,sq2,dot2]
  ring

theorem across (h r : ℝ) (w x y z : V2) :
    Plane.det w (bend h y z r-x) =
    (1-r)*Plane.det w (y-x) + r*Plane.det w (z-x) - h*r*(1-r)*dot2 w (z-y) := by
  simp only [Plane.det,bend,Prod.fst_sub,Prod.snd_sub,dot2]
  ring

theorem square (a : V2) : 0 ≤ sq2 a := by
  simp only [sq2,dot2]
  nlinarith only [sq_nonneg a.1,sq_nonneg a.2]

theorem both {a b : V2} (p : Tight a) (q : Tight b) :
    |(b-a).1| ≤ 6 ∧ |(b-a).2| ≤ 6 := by
  simp only [Prod.fst_sub,Prod.snd_sub,abs_le]
  constructor <;> constructor <;>
    linarith only [(abs_le.mp p.1).1,(abs_le.mp p.1).2,(abs_le.mp q.1).1,(abs_le.mp q.1).2,
      (abs_le.mp p.2).1,(abs_le.mp p.2).2,(abs_le.mp q.2).1,(abs_le.mp q.2).2]

theorem small_dot {a b x : V2} (p : |x.1| ≤ 12) (q : |x.2| ≤ 12)
    (s : Tight a) (v : Tight b) : |dot2 x (b-a)| ≤ 144 := by
  obtain ⟨l,g⟩ := both s v
  unfold dot2
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul p l (abs_nonneg _) (by norm_num),
    mul_le_mul q g (abs_nonneg _) (by norm_num)]

theorem bend_bound (p : 0 ≤ t) (q : t ≤ u) (l : u ≤ 1) : |1-t-u| ≤ 1 :=
  abs_le.mpr ⟨by linarith,by linarith⟩

theorem ray_bound {a b : V2} (p : 0 ≤ t) (q : t ≤ u) (l : u ≤ 1)
    (a₀ : Tight a) (b₀ : Tight b) (s : 0 < h) (v : h ≤ 1) :
    |(ray h a b t u).1| ≤ 12 ∧ |(ray h a b t u).2| ≤ 12 := by
  obtain ⟨e,g⟩ := both a₀ b₀
  simp only [Prod.fst_sub,Prod.snd_sub] at e g
  have k : |h*(1-t-u)| ≤ 1 := by
    rw [abs_mul,abs_of_pos s]
    exact (mul_le_of_le_one_left (abs_nonneg _) v).trans (bend_bound p q l)
  simp only [ray]
  constructor
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith only [e,mul_le_mul k g (abs_nonneg _) (by norm_num)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  linarith only [g,mul_le_mul k e (abs_nonneg _) (by norm_num)]

theorem Base.far (H : Base h f) (p : 0 ≤ t) (q : t ≤ u) (l : u ≤ 1)
    {i j : Fin n} (ne : i ≠ j) (ne' : i+1 ≠ j) :
    300*h < Plane.det (ray h (f i) (f (i+1)) t u) (f j-bend h (f i) (f (i+1)) t) := by
  rw [shift]
  obtain ⟨e,g⟩ := both (H.box i) (H.box (i+1))
  have bound := small_dot (e.trans (by norm_num : (6:ℝ) ≤ 12))
    (g.trans (by norm_num : (6:ℝ) ≤ 12)) (H.box i) (H.box j)
  have a : |(1-t-u)*dot2 (f (i+1)-f i) (f j-f i)| ≤ 144 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (bend_bound p q l)).trans bound
  have b := mul_nonneg (mul_nonneg (mul_nonneg H.pos.le p) (p.trans q))
    (square (f (i+1)-f i))
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp a).1 H.pos.le,b,H.support i j ne ne',H.pos]

theorem Base.weak (H : Base h f) (p : 0 ≤ t) (q : t ≤ u) (l : u ≤ 1)
    (i j : Fin n) :
    0 ≤ Plane.det (ray h (f i) (f (i+1)) t u) (f j-bend h (f i) (f (i+1)) t) := by
  by_cases e : i = j
  · subst j
    have a := local_det h t u 0 (f i) (f (i+1))
    rw [at_zero] at a
    rw [a]
    exact mul_nonneg (mul_nonneg H.pos.le (mul_nonneg_of_nonpos_of_nonpos
      (by linarith) (by linarith))) (square _)
  by_cases g : i+1 = j
  · subst j
    have a := local_det h t u 1 (f i) (f (i+1))
    rw [at_one] at a
    rw [a]
    exact mul_nonneg (mul_nonneg H.pos.le (mul_nonneg
      (by linarith) (by linarith))) (square _)
  linarith only [H.pos,H.far p q l e g]

theorem Base.other (H : Base h f) (p : 0 ≤ t) (q : t ≤ u) (l : u ≤ 1)
    (a : 0 < r) (b : r < 1) {i j : Fin n}
    (away : (i ≠ j ∧ i+1 ≠ j) ∨ (i ≠ j+1 ∧ i+1 ≠ j+1)) :
    0 < Plane.det (ray h (f i) (f (i+1)) t u)
      (bend h (f j) (f (j+1)) r-bend h (f i) (f (i+1)) t) := by
  rw [across]
  obtain ⟨e,g⟩ := ray_bound p q l (H.box i) (H.box (i+1)) H.pos H.hi
  have z := (abs_le.mp (small_dot e g (H.box j) (H.box (j+1)))).2
  have k := mul_le_mul_of_nonneg_left z (mul_nonneg
    (mul_nonneg H.pos.le a.le) (show 0 ≤ 1-r by linarith))
  rcases away with w|w
  · linarith only [k,mul_lt_mul_of_pos_left (H.far p q l w.1 w.2)
      (show 0 < 1-r by linarith),mul_le_mul_of_nonneg_left (H.weak p q l i (j+1)) a.le,
      mul_nonneg (show 0 ≤ h*(1-r) by exact mul_nonneg H.pos.le (by linarith))
        (show 0 ≤ 300-144*r by linarith)]
  linarith only [k,mul_lt_mul_of_pos_left (H.far p q l w.1 w.2) a,
    mul_le_mul_of_nonneg_left (H.weak p q l i j) (show 0 ≤ 1-r by linarith),
    mul_nonneg (mul_nonneg H.pos.le a.le) (show 0 ≤ 300-144*(1-r) by linarith)]

end VertexDecision.Ten.End
