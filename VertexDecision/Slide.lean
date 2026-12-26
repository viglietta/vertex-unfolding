import VertexDecision.PlaneTest
import Mathlib.Analysis.Convex.Topology

noncomputable section
namespace VertexDecision.Slide
open Flare

structure Split (A B : Set V2) : Prop where
  left : Convex ℝ A
  right : Convex ℝ B
  inLeft : (interior A).Nonempty
  inRight : (interior B).Nonempty
  disjoint : Disjoint (interior A) (interior B)

variable {A B : Set V2}

theorem Split.excludes (h : Split A B) {p : V2} (hp : p ∈ B) : p ∉ interior A := by
  intro k
  have h' := h.disjoint.closure_right isOpen_interior
  rw [h.right.closure_interior_eq_closure_of_nonempty_interior h.inRight] at h'
  exact Set.disjoint_left.mp h' k (subset_closure hp)

private theorem not_flat (S : Set V2) (c : Convex ℝ S) (i : (interior S).Nonempty) :
    ¬ Flat S := by
  intro bad
  have h := (separation_iff S S).mpr (.inl bad)
  rw [c.convexHull_eq] at h
  obtain ⟨x,hx⟩ := i
  exact Set.disjoint_left.mp h hx hx

theorem Split.normal (h : Split A B) : ∃ n : V2, sq2 n = 1 ∧
    ∀ x ∈ A, ∀ y ∈ B, dot2 n x ≤ dot2 n y := by
  have c := (separation_iff A B).mp (by
    rw [h.left.convexHull_eq,h.right.convexHull_eq]
    exact h.disjoint)
  rcases c with f|f|⟨a,t,nz,l,r⟩
  · exact (not_flat _ h.left h.inLeft f).elim
  · exact (not_flat _ h.right h.inRight f).elim
  have pos : 0 < sq2 a := by
    by_contra! bad
    simp only [sq2,dot2] at bad
    exact nz (Prod.ext (by change a.1=0; nlinarith [sq_nonneg a.2])
      (by change a.2=0; nlinarith [sq_nonneg a.1]))
  let u := Real.sqrt (sq2 a)
  have hu : 0 < u := Real.sqrt_pos.mpr pos
  have he : u^2 = sq2 a := Real.sq_sqrt pos.le
  refine ⟨u⁻¹ • a,?_,?_⟩
  · have e : sq2 (u⁻¹ • a) = (u⁻¹)^2 * sq2 a := by
      simp only [sq2,dot2,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    rw [e,←he,←mul_pow,inv_mul_cancel₀ hu.ne',one_pow]
  · intro x hx y hy
    have e (z : V2) : dot2 (u⁻¹ • a) z = u⁻¹ * dot2 a z := by
      simp [dot2]; ring
    rw [e,e]
    exact mul_le_mul_of_nonneg_left ((l x hx).trans (r y hy)) (by positivity)

def E : V2 := (1,0)
def N : V2 := (0,1)

structure Front (p u v q : V2) : Prop where
  witness : ∃ A B : Set V2, Split A B ∧ p - (1/10 : ℝ) • u ∈ A ∧
    p + (1/10 : ℝ) • u ∈ A ∧ p - (3:ℝ) • v ∈ A ∧ q ∈ B

theorem front_of_pair {p u v q a b : V2} (h : Split A B)
    (l : p - (1/10 : ℝ) • u ∈ A) (r : p + (1/10 : ℝ) • u ∈ A)
    (base : p - (3:ℝ) • v ∈ A) (ha : a ∈ B) (hb : b ∈ B)
    (eq : q = (1/2 : ℝ) • a + (1/2 : ℝ) • b) : Front p u v q := by
  exact ⟨A,B,h,l,r,base,eq.symm ▸ h.right ha hb (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)⟩

theorem Front.side {p u v q : V2} {x y : ℝ} (h : Front p u v q)
    (indep : Plane.det u v ≠ 0) (eq : q = p + x • u + y • v)
    (small : |x| ≤ 1/20) (near : -1 ≤ y) : 0 ≤ y := by
  by_contra! bad
  obtain ⟨⟨L,R,sep,l,r,b,k⟩⟩ := h
  apply sep.excludes k
  apply OpenTriangle.mem_interior sep.left b l r
  · have e : Plane.det (p - (1/10:ℝ) • u - (p - (3:ℝ) • v))
        (p + (1/10:ℝ) • u - (p - (3:ℝ) • v)) = -3/5 * Plane.det u v := by
      simp [Plane.det]; ring
    rw [e]
    exact mul_ne_zero (by norm_num) indep
  · obtain ⟨lo,hi⟩ := abs_le.mp small
    refine ⟨(1+y/3-10*x)/2,(1+y/3+10*x)/2,by linarith,by linarith,by linarith,?_⟩
    rw [eq]
    apply Prod.ext <;> simp <;> ring

structure Axes (u v : V2) : Prop where
  first : sq2 u = 1
  second : sq2 v = 1
  perp : dot2 u v = 0

variable {u v n p : V2} {s : ℝ}

theorem Axes.square (h : Axes u v) (n : V2) :
    (dot2 n u)^2 + (dot2 n v)^2 = sq2 n := by
  obtain ⟨a,b,c⟩ := h
  simp only [sq2,dot2] at *
  have rel : v.1^2 = u.2^2 := by
    linear_combination -v.1^2 * a + u.2^2 * b + (u.1*v.1-u.2*v.2)*c
  have cross : u.1*u.2 = -(v.1*v.2) := by
    linear_combination -v.1*v.2 * a - u.1*u.2 * b + (u.1*v.2+u.2*v.1)*c
  linear_combination (n.1^2 * a + n.2^2 * b) + (n.1^2 - n.2^2)*rel +
    2*n.1*n.2*cross

private theorem unit_box {x : V2} (h : sq2 x = 1) : |x.1| ≤ 1 ∧ |x.2| ≤ 1 := by
  unfold sq2 dot2 at h
  rw [abs_le,abs_le]
  constructor <;> constructor <;> nlinarith [sq_nonneg x.1,sq_nonneg x.2]

private theorem near_axis {a b : ℝ} (pos : 0 < s) (sm : s ≤ 1/10000)
    (unit : a^2 + b^2 = 1) (cone : |a| ≤ s*b + 12*s^2) :
    |a| ≤ 11/10*s ∧ 1 - s ≤ b := by
  have l : b ≤ 1 := by nlinarith [sq_nonneg a]
  have bmin : -12*s ≤ b := by
    apply le_of_mul_le_mul_left _ pos
    linarith [abs_nonneg a]
  have aa : |a| ≤ 11/10*s := by nlinarith
  refine ⟨aa, ?_⟩
  have lim := (sq_le_sq₀ (abs_nonneg a) (show 0 ≤ 11/10*s by positivity)).mpr aa
  rw [sq_abs] at lim
  by_contra! h
  have aux : 0 < b + (1-s) := by linarith
  nlinarith [mul_pos aux (sub_pos.mpr h)]

structure Tips (s : ℝ) (p u v : V2) : Prop where
  witness : ∃ A B : Set V2, Split A B ∧ p ∈ A ∧ (0:V2) ∈ B ∧
    p + (1/2:ℝ) • (u - s • v) ∈ A ∧ p + (1/2:ℝ) • (-u - s • v) ∈ A ∧
    ((1/2, s/2) : V2) ∈ B ∧ ((-1/2, s/2) : V2) ∈ B

def Near (r : ℝ) (z : V2) := |z.1| ≤ r ∧ |z.2| ≤ r

theorem chain {b : V2} (h : sq2 b = 2*s^4) (k : sq2 (p-b) = 2*s^4) :
    Near (3*s^2) p := by
  simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub] at h k
  have bound : p.1^2+p.2^2 ≤ 8*s^4 := by
    nlinarith [sq_nonneg (p.1-2*b.1),sq_nonneg (p.2-2*b.2)]
  have ge : 0 ≤ 3*s^2 := by positivity
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) ge).mp
    rw [sq_abs]; nlinarith [sq_nonneg p.2, sq_nonneg (s^2)]
  · apply (sq_le_sq₀ (abs_nonneg _) ge).mp
    rw [sq_abs]; nlinarith [sq_nonneg p.1, sq_nonneg (s^2)]

theorem Tips.normal (h : Tips s p u v) (axes : Axes u v) (pos : 0 < s)
    (sm : s ≤ 1/10000) (near : Near (3*s^2) p) :
    ∃ n : V2, sq2 n = 1 ∧ |n.1| ≤ 11/10*s ∧ 1-s ≤ n.2 ∧
      |dot2 n u| ≤ 11/10*s ∧ 1-s ≤ dot2 n v := by
  obtain ⟨⟨A,B,sep,P,O,a,b,c,d⟩⟩ := h
  obtain ⟨n,unit,sup⟩ := sep.normal
  obtain ⟨xx,yy⟩ := unit_box unit
  have coord (x z : ℝ) (i : |x| ≤ 1) (j : |z| ≤ 3*s^2) : -(3*s^2) ≤ x*z := by
    have q := mul_le_mul i j (abs_nonneg z) zero_le_one
    rw [← abs_mul,one_mul] at q
    exact (abs_le.mp q).1
  have low : -(6*s^2) ≤ dot2 n p := by
    unfold dot2
    linarith [coord _ _ xx near.1,coord _ _ yy near.2]
  have c' := sup p P _ c
  have d' := sup p P _ d
  have a' := sup _ a _ O
  have b' := sup _ b _ O
  have cone1 : |n.1| ≤ s*n.2+12*s^2 := by
    simp only [dot2] at low c' d'
    rw [abs_le]
    constructor <;> linarith only [c',d',low]
  have cone2 : |dot2 n u| ≤ s*dot2 n v + 12*s^2 := by
    simp [dot2] at low a' b' ⊢
    rw [abs_le]
    constructor <;> linarith only [a',b',low]
  obtain ⟨i,j⟩ := near_axis pos sm
    (show n.1^2+n.2^2=1 by simpa only [sq2,dot2,pow_two] using unit) cone1
  exact ⟨n,unit,i,j,near_axis pos sm ((axes.square n).trans unit) cone2⟩

private theorem axis_estimate {a b : ℝ} (sm : s ≤ 1/10000)
    (unit : a^2+b^2=1) (ax : |a| ≤ 11/10*s) (ay : 1-s ≤ b) :
    1-b ≤ s^2 := by
  have pos : 0 ≤ s := by linarith [abs_nonneg a]
  have aa := (sq_le_sq₀ (abs_nonneg a) (show 0 ≤ 11/10*s by positivity)).mpr ax
  rw [sq_abs] at aa
  have top : b ≤ 1 := by nlinarith [sq_nonneg a]
  nlinarith [mul_nonneg (sub_nonneg.mpr top) (show 0 ≤ b-1/2 by linarith)]

theorem Tips.coarse (h : Tips s p u v) (axes : Axes u v) (pos : 0 < s)
    (sm : s ≤ 1/10000) (near : Near (3*s^2) p) :
    Near (3*s) (v-N) ∧ |u.2| ≤ 3*s := by
  obtain ⟨z,unit,x,y,w,r⟩ := h.normal axes pos sm near
  have est := axis_estimate sm ((axes.square z).trans unit) w r
  have orient := axes.second
  have close : sq2 (v-z) ≤ 2*s^2 := by
    simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub] at orient unit est ⊢
    linarith
  have diff : |v.1-z.1| ≤ 3/2*s := by
    apply (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ 3/2*s by positivity)).mp
    simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub] at close
    rw [sq_abs]
    nlinarith [sq_nonneg (v.2-z.2),sq_nonneg s]
  have diff' : |v.2-z.2| ≤ 3/2*s := by
    apply (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ 3/2*s by positivity)).mp
    simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub] at close
    rw [sq_abs]
    nlinarith [sq_nonneg (v.1-z.1),sq_nonneg s]
  have main : |v.1| ≤ 3*s := by
    have d := abs_add_le (v.1-z.1) z.1
    rw [sub_add_cancel] at d
    linarith
  have side : |v.2-1| ≤ 3*s := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp diff').1,(abs_le.mp (unit_box orient).2).2]
  have e := axes.square N
  have f : u.2^2 = v.1^2 := by
    simp [N,sq2,dot2] at e orient
    linarith
  refine ⟨by simpa [Near,N] using And.intro main side, ?_⟩
  rw [show |u.2| = |v.1| by
    apply (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp; rwa [sq_abs,sq_abs]]
  exact main

structure Branches (s : ℝ) (p u v : V2) : Prop where
  witness : ∃ A B : Set V2, Split A B ∧
    (∀ q : V2, Near (1/2) (q - ((8,-s^2) : V2)) → q ∈ interior A) ∧
    p - (8:ℝ) • u + s^2 • v ∈ B

theorem orientation (tip : Tips s p u v) (branches : Branches s p u v)
    (axes : Axes u v) (pos : 0 < s) (sm : s ≤ 1/10000) (near : Near (3*s^2) p) :
    Near (3*s) (u-E) ∧ Near (3*s) (v-N) := by
  obtain ⟨dv,dy⟩ := tip.coarse axes pos sm near
  suffices horiz : |u.1-1| ≤ 3*s by
    exact ⟨by simpa [Near,E] using And.intro horiz dy,dv⟩
  have lim : (1-3*s)^2 ≤ u.1^2 := by
    have m := (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ 3*s by positivity)).mpr dy
    rw [sq_abs] at m
    have first := axes.first
    unfold sq2 dot2 at first
    nlinarith
  have ubox := abs_le.mp (unit_box axes.first).1
  by_contra! bad
  have left : u.1 ≤ -1+3*s := by
    have low : u.1-1 < -(3*s) := by
      rcases lt_abs.mp bad with a|a <;> linarith
    by_contra! r
    nlinarith [mul_pos (sub_pos.mpr low) (sub_pos.mpr r)]
  obtain ⟨⟨A,B,sep,inside,key⟩⟩ := branches
  apply sep.excludes key
  apply inside
  obtain ⟨px,py⟩ := near
  have bound (z : ℝ) (k : |z| ≤ 1) : -(s^2) ≤ s^2*z ∧ s^2*z ≤ s^2 := by
    obtain ⟨lo,hi⟩ := abs_le.mp k
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left lo (sq_nonneg s),
      mul_le_mul_of_nonneg_left hi (sq_nonneg s)]
  obtain ⟨vx,vy⟩ := unit_box axes.second
  have ax := bound _ vx
  have ay := bound _ vy
  have ss : s^2 ≤ s := by nlinarith
  simp only [Near,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_le] at px py dy ⊢
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem Front.up {c q : V2} (h : Front c E N q) (bound : Near (1/20) (q-c)) :
    c.2 ≤ q.2 := by
  simp only [Near,Prod.fst_sub,Prod.snd_sub] at bound
  have k := h.side (x := q.1-c.1) (y := q.2-c.2)
    (by norm_num [Plane.det,E,N]) (by apply Prod.ext <;> simp [E,N])
    bound.1 (by linarith [(abs_le.mp bound.2).1])
  exact sub_nonneg.mp k

theorem Front.down {c q : V2} (h : Front c E (-N) q) (bound : Near (1/20) (q-c)) :
    q.2 ≤ c.2 := by
  simp only [Near,Prod.fst_sub,Prod.snd_sub] at bound
  have k := h.side (x := q.1-c.1) (y := c.2-q.2)
    (by norm_num [Plane.det,E,N]) (by apply Prod.ext <;> simp [E,N])
    bound.1 (by linarith [(abs_le.mp bound.2).2])
  exact sub_nonneg.mp k

theorem Front.east {c q : V2} (h : Front c N E q) (bound : Near (1/20) (q-c)) :
    c.1 ≤ q.1 := by
  simp only [Near,Prod.fst_sub,Prod.snd_sub] at bound
  have k := h.side (x := q.2-c.2) (y := q.1-c.1)
    (by norm_num [Plane.det,E,N]) (by apply Prod.ext <;> simp [E,N])
    bound.2 (by linarith [(abs_le.mp bound.1).1])
  exact sub_nonneg.mp k

theorem Front.west {c q : V2} (h : Front c N (-E) q) (bound : Near (1/20) (q-c)) :
    q.1 ≤ c.1 := by
  simp only [Near,Prod.fst_sub,Prod.snd_sub] at bound
  have k := h.side (x := q.2-c.2) (y := c.1-q.1)
    (by norm_num [Plane.det,E,N]) (by apply Prod.ext <;> simp [E,N])
    bound.2 (by linarith [(abs_le.mp bound.1).2])
  exact sub_nonneg.mp k

def move (s : ℝ) (p u v z : V2) := p + z.1 • u + (z.2+2*s^2) • v

structure Tether (s : ℝ) (p u v : V2) : Prop where
  positive : 0 < s
  small : s ≤ 1/10000
  axes : Axes u v
  tip : Tips s p u v
  branch : Branches s p u v
  bend : ∃ b : V2, sq2 b = 2*s^4 ∧ sq2 (p-b) = 2*s^4

theorem Tether.shift (t : Tether s p u v) : Near (3*s^2) p := by
  obtain ⟨b,h,k⟩ := t.bend
  exact chain h k

theorem Tether.tilt (t : Tether s p u v) :
    Near (3*s) (u-E) ∧ Near (3*s) (v-N) :=
  orientation t.tip t.branch t.axes t.positive t.small t.shift

private theorem sum_bound {r a b x y w z : ℝ} (hs : 0 < s) (small : s ≤ 1/10000)
    (hw : |w| ≤ 3*s^2) (hz : |z| ≤ 1)
    (ha : |a| ≤ 3*s) (hb : |b| ≤ 3*s) (hx : |x| ≤ r) (hy : |y| ≤ r) :
    |w + x*a + y*b + 2*s^2*z| ≤ (6*r+4)*s := by
  have h₁ := mul_le_mul hx ha (abs_nonneg _) ((abs_nonneg _).trans hx)
  have h₂ := mul_le_mul hy hb (abs_nonneg _) ((abs_nonneg _).trans hy)
  have h₃ := mul_le_mul_of_nonneg_left hz (sq_nonneg s)
  rw [← abs_mul] at h₁ h₂
  rw [← abs_of_nonneg (sq_nonneg s),← abs_mul] at h₃
  rw [abs_of_nonneg (sq_nonneg s)] at h₃
  have h₄ : 5*s^2 ≤ 4*s := by nlinarith
  have h₅ : |2*s^2*z| ≤ 2*s^2 := by
    rw [mul_assoc,abs_mul,show |(2:ℝ)| = 2 by norm_num]; linarith
  linarith [abs_add_le w (x*a),abs_add_le (w+x*a) (y*b),
    abs_add_le (w+x*a+y*b) (2*s^2*z)]

theorem Tether.near (t : Tether s p u v) {z : V2} {r : ℝ} (loc : Near r z) :
    Near ((6*r+4)*s) (move s p u v z-z) := by
  obtain ⟨e,n⟩ := t.tilt
  obtain ⟨a,b⟩ := unit_box t.axes.second
  have x := sum_bound t.positive t.small t.shift.1 a e.1 n.1 loc.1 loc.2
  have y := sum_bound t.positive t.small t.shift.2 b e.2 n.2 loc.1 loc.2
  simp only [E,N,move,Near,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at x y ⊢
  constructor
  · convert x using 2
    ring
  · convert y using 2
    ring

theorem Tether.exact (t : Tether s p u v) (z : u.2 = 0 ∨ v.1 = 0) :
    u = E ∧ v = N := by
  have a := t.axes.first
  have b := t.axes.second
  have c := t.axes.perp
  obtain ⟨hu,hv⟩ := t.tilt
  have xu : 0 < u.1 := by
    have x := (abs_le.mp hu.1).1
    simp [E] at x
    linarith [t.small]
  have yv : 0 < v.2 := by
    have y := (abs_le.mp hv.2).1
    simp [N] at y
    linarith [t.small]
  unfold sq2 dot2 at a b c
  have both : u.2 = 0 ∧ v.1 = 0 := by
    rcases z with l | r
    · rw [l,zero_mul,add_zero] at c
      exact ⟨l,(mul_eq_zero.mp c).resolve_left xu.ne'⟩
    · rw [r,mul_zero,zero_add] at c
      exact ⟨(mul_eq_zero.mp c).resolve_right yv.ne',r⟩
  rw [both.1] at a
  rw [both.2] at b
  exact ⟨Prod.ext (by change u.1=1; nlinarith) both.1,
    Prod.ext both.2 (by change v.2=1; nlinarith)⟩

def Across (T W : V2) (s : ℝ) (p u v c : V2) (D R : ℝ) : Prop :=
  let a := c-D • T
  let b := c+D • T
  0 < D ∧ (6*R+4)*s ≤ 1/20 ∧ Near R a ∧ Near R c ∧ Near R b ∧
  Front a T W (move s p u v a) ∧ Front c T (-W) (move s p u v c) ∧
    Front b T W (move s p u v b)

theorem Tether.nearby (t : Tether s p u v) {z : V2} {r : ℝ} (loc : Near r z)
    (small : (6*r+4)*s ≤ 1/20) : Near (1/20) (move s p u v z-z) :=
  ⟨(t.near loc).1.trans small,(t.near loc).2.trans small⟩

private theorem squeeze {D x y : ℝ} (hd : 0 < D) (a : 0 ≤ y-D*x)
    (b : y ≤ 0) (c : 0 ≤ y+D*x) : x=0 ∧ y=0 := by
  have e : D*x = 0 := by linarith
  exact ⟨(mul_eq_zero.mp e).resolve_left hd.ne',by linarith⟩

theorem Tether.horizontal (t : Tether s p u v) {c : V2} {D R : ℝ}
    (slide : Across E N s p u v c D R) :
    u = E ∧ v = N ∧ ∀ z, move s p u v z = z + (p.1,0) := by
  obtain ⟨hd,sm,l,m,r,f,g,h⟩ := slide
  have a := f.up (t.nearby l sm)
  have b := g.down (t.nearby m sm)
  have k := h.up (t.nearby r sm)
  simp only [move,E,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at a b k
  obtain ⟨ux,eq⟩ := squeeze (x := u.2)
    (y := p.2+c.1*u.2+(c.2+2*s^2)*v.2-c.2) hd (by linarith) (by linarith) (by linarith)
  obtain ⟨rfl,rfl⟩ := t.exact (.inl ux)
  refine ⟨rfl,rfl,fun z => ?_⟩
  apply Prod.ext <;> simp [E,N,move] at eq ⊢ <;> linarith

theorem Tether.vertical (t : Tether s p u v) {c : V2} {D R : ℝ}
    (slide : Across N E s p u v c D R) :
    u = E ∧ v = N ∧ ∀ z, move s p u v z = z + (0,p.2+2*s^2) := by
  obtain ⟨hd,sm,l,m,r,f,g,h⟩ := slide
  have a := f.east (t.nearby l sm)
  have b := g.west (t.nearby m sm)
  have k := h.east (t.nearby r sm)
  simp only [move,N,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at a b k
  obtain ⟨vx,eq⟩ := squeeze (x := v.1)
    (y := p.1+c.1*u.1+(c.2+2*s^2)*v.1-c.1) hd (by linarith) (by linarith) (by linarith)
  obtain ⟨rfl,rfl⟩ := t.exact (.inr vx)
  refine ⟨rfl,rfl,fun z => ?_⟩
  apply Prod.ext <;> simp [E,N,move] at eq ⊢ <;> linarith

theorem diagonal {c a t : V2} (small : Near (1/20) t)
    (f : Front c (E+N) N (c+t)) (g : Front a (E+N) (-N) (a+t)) :
    t.1 = t.2 := by
  obtain ⟨x,y⟩ := small
  have i := f.side (x := t.1) (y := t.2-t.1)
    (by norm_num [Plane.det,E,N]) (by apply Prod.ext <;> simp [E,N])
    x (by linarith [(abs_le.mp x).2,(abs_le.mp y).1])
  have j := g.side (x := t.1) (y := t.1-t.2)
    (by norm_num [Plane.det,E,N]) (by apply Prod.ext <;> simp [E,N])
    x (by linarith [(abs_le.mp x).1,(abs_le.mp y).2])
  exact le_antisymm (sub_nonneg.mp i) (sub_nonneg.mp j)

theorem translate_horizontal {c a t : V2} (small : Near (1/20) t)
    (f : Front c E N (c+t)) (g : Front a E (-N) (a+t)) : t.2 = 0 := by
  have i := f.up (by rw [add_sub_cancel_left]; exact small)
  have j := g.down (by rw [add_sub_cancel_left]; exact small)
  simp only [Prod.snd_add] at i j
  linarith

theorem scalar_lower {c q : V2} {shift threshold : ℝ}
    (contact : Front c N E q)
    (dx : q.1 - c.1 = shift - threshold) (near : Near (1/20) (q-c)) :
    threshold ≤ shift := by linarith [contact.east near]

theorem scalar_upper {c q : V2} {shift threshold : ℝ}
    (contact : Front c N (-E) q)
    (dx : q.1 - c.1 = shift - threshold) (near : Near (1/20) (q-c)) :
    shift ≤ threshold := by linarith [contact.west near]

def Turn (p : V2) (a : ℝ) : V2 := (p.1/2-a*p.2,p.2/2+a*p.1)

theorem bend_exists {d : ℝ} (hd : 0 < d) (hx : |p.1| ≤ d/100)
    (hy : |p.2+2*d| ≤ d/100) :
    ∃ b : V2, sq2 b = 2*d^2 ∧ sq2 (p-b) = 2*d^2 ∧
      |b.1-d| ≤ d/25 ∧ |b.2+d| ≤ d/25 := by
  obtain ⟨xl,xr⟩ := abs_le.mp hx
  obtain ⟨yl,yr⟩ := abs_le.mp hy
  have lower : 396/100*d^2 ≤ sq2 p := by
    unfold sq2 dot2
    nlinarith [sq_nonneg p.1,mul_nonneg (sub_nonneg.mpr yr)
      (show 0 ≤ 199/100*d-p.2 by linarith)]
  have upper : sq2 p ≤ 405/100*d^2 := by
    unfold sq2 dot2
    nlinarith [mul_nonneg (sub_nonneg.mpr xr) (sub_nonneg.mpr xl),
      mul_nonneg (sub_nonneg.mpr yl) (show 0 ≤ 201/100*d-p.2 by linarith)]
  have pos : 0 < sq2 p := lt_of_lt_of_le (by positivity) lower
  let a := Real.sqrt ((8*d^2-sq2 p)/(4*sq2 p))
  have hb : a^2 * (4*sq2 p) = 8*d^2-sq2 p := by
    have h : 0 ≤ (8*d^2-sq2 p)/(4*sq2 p) :=
      div_nonneg (by nlinarith [sq_nonneg d]) (by positivity)
    dsimp [a]
    rw [Real.sq_sqrt h,div_mul_cancel₀ _ (by positivity)]
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have a1 : 49/100 ≤ a := by
    apply (sq_le_sq₀ (by norm_num) ha).mp
    apply le_of_mul_le_mul_right _ (show 0 < 4*sq2 p by positivity)
    rw [hb]
    nlinarith
  have a2 : a ≤ 51/100 := by
    apply (sq_le_sq₀ ha (by norm_num)).mp
    apply le_of_mul_le_mul_right _ (show 0 < 4*sq2 p by positivity)
    rw [hb]
    nlinarith
  refine ⟨Turn p a,?_,?_,?_,?_⟩
  · simp only [Turn,sq2,dot2] at hb ⊢
    linear_combination hb/4
  · simp only [Turn,sq2,dot2,Prod.fst_sub,Prod.snd_sub] at hb ⊢
    linear_combination hb/4
  · simp only [Turn,abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left yr ha,
      mul_le_mul_of_nonneg_left yl ha]
  · simp only [Turn,abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left xl ha,
      mul_le_mul_of_nonneg_left xr ha]

def between (a b t : ℝ) := a < t ∧ t < b ∨ b < t ∧ t < a

def LinkPoint (η : ℝ) (v z : V2) : Prop :=
  ∃ a : ℝ, (a = -1/5 ∨ a = 1/5) ∧
   (z = Turn v a ∨
    z = Turn (Turn v a) (η/4) ∨
    z = v + Turn (Turn v a - v) (η/4))

theorem link_inside {d η : ℝ} (hd : 0 < d)
    (x : |v.1-d| ≤ d/10) (y : |(|v.2|)-d| ≤ d/10) (e : |η| ≤ 1/10)
    {z : V2} (w : LinkPoint η v z) : between 0 v.2 z.2 := by
  obtain ⟨xl,xr⟩ := abs_le.mp x
  obtain ⟨yl,yr⟩ := abs_le.mp y
  have x1 : |η*v.1| ≤ 11/100*d := by
    rw [abs_mul,abs_of_pos (by linarith : 0 < v.1)]
    nlinarith
  have y1 : |η*v.2| ≤ 11/100*d := by
    rw [abs_mul]
    nlinarith [abs_nonneg v.2]
  obtain ⟨a,ha,hz⟩ := w
  obtain ⟨l,r⟩ := abs_le.mp x1
  obtain ⟨l',r'⟩ := abs_le.mp y1
  rcases le_total v.2 0 with neg | pos
  · rw [abs_of_nonpos neg] at yl yr
    right
    rcases ha with rfl|rfl <;> rcases hz with rfl|rfl|rfl <;>
      simp only [Turn,Prod.fst_sub,Prod.snd_sub,Prod.snd_add] <;>
      constructor <;> linarith only [xl,xr,yl,yr,l,r,l',r',hd]
  · rw [abs_of_nonneg pos] at yl yr
    left
    rcases ha with rfl|rfl <;> rcases hz with rfl|rfl|rfl <;>
      simp only [Turn,Prod.fst_sub,Prod.snd_sub,Prod.snd_add] <;>
      constructor <;> linarith only [xl,xr,yl,yr,l,r,l',r',hd]

theorem tether_positions {d η : ℝ} (hd : 0 < d) (he : |η| ≤ 1/10)
    (hx : |p.1| ≤ d/100) (hy : |p.2+2*d| ≤ d/100) :
    ∃ b : V2, sq2 b = 2*d^2 ∧ sq2 (p-b) = 2*d^2 ∧
      p.2 < b.2 ∧ b.2 < 0 ∧
      (∀ z, LinkPoint η b z → b.2 < z.2 ∧ z.2 < 0) ∧
      (∀ z, LinkPoint η (b-p) z → p.2 < (p+z).2 ∧ (p+z).2 < b.2) := by
  obtain ⟨b,q,r,x,y⟩ := bend_exists hd hx hy
  obtain ⟨xl,xr⟩ := abs_le.mp x
  obtain ⟨yl,yr⟩ := abs_le.mp y
  obtain ⟨px,qx⟩ := abs_le.mp hx
  obtain ⟨py,qy⟩ := abs_le.mp hy
  have h : p.2 < b.2 := by linarith
  have k : b.2 < 0 := by linarith
  refine ⟨b,q,r,h,k,?_,?_⟩
  · intro z hz
    have hx' : |b.1-d| ≤ d/10 := by linarith
    have hy' : |(|b.2|)-d| ≤ d/10 := by
      rw [abs_of_neg k,abs_le]
      constructor <;> linarith
    rcases link_inside hd hx' hy' he hz with bad|ok
    · linarith [bad.1,bad.2]
    · exact ok
  · intro z hz
    have hx' : |(b-p).1-d| ≤ d/10 := by
      rw [Prod.fst_sub,abs_le]
      constructor <;> linarith
    have hy' : |(|(b-p).2|)-d| ≤ d/10 := by
      rw [Prod.snd_sub,abs_of_pos (sub_pos.mpr h),abs_le]
      constructor <;> linarith
    have f := link_inside hd hx' hy' he hz
    simp only [between,Prod.snd_sub] at f
    rw [Prod.snd_add]
    rcases f with ⟨l,m⟩|⟨l,m⟩ <;> constructor <;> linarith

end VertexDecision.Slide
