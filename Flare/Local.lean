import Flare.Sections
import Flare.Stretch
import Flare.Rational

noncomputable section

namespace Flare.Sections

open Corner Panel Filter

theorem dot_add_left (a b c : Space) : dot3 (a + b) c = dot3 a c + dot3 b c := by
  simp [dot3]; ring

theorem dot_add_right (a b c : Space) : dot3 a (b + c) = dot3 a b + dot3 a c := by
  simp [dot3]; ring

theorem dot_sub_right (a b c : Space) : dot3 a (b - c) = dot3 a b - dot3 a c := by
  simp [dot3]; ring

theorem dot_scale_left (t : ℝ) (a b : Space) : dot3 (t • a) b = t * dot3 a b := by
  simp [dot3]; ring

theorem dot_scale_right (t : ℝ) (a b : Space) : dot3 a (t • b) = t * dot3 a b := by
  simp [dot3]; ring

def Form.ofDot (n : Space) (d : ℝ) : Form := ⟨n.1, n.2.1, n.2.2, d⟩

theorem Form.eval_dot (n : Space) (d : ℝ) (x : Space) :
    (Form.ofDot n d).atPt x = dot3 n x + d := rfl

structure Frame where
  o : Space
  e : Space
  f : Space
  u : Space

def Frame.ofRim (p r s u : Space) : Frame := ⟨p, r - p, s - r, u⟩

def Frame.map (B : Frame) (x : Space) : Space := B.o + x.1 • B.e + x.2.1 • B.f + x.2.2 • B.u

theorem Frame.dot (B : Frame) (x n : Space) :
    dot3 n (B.map x) =
      dot3 n B.o + x.1 * dot3 n B.e + x.2.1 * dot3 n B.f + x.2.2 * dot3 n B.u := by
  simp only [map, dot_add_right, dot_scale_right]

def Transports (g : Space → Space) : Prop :=
  ∀ l : Form, ∃ k : Form, ∀ x : Space, k.atPt (g x) = l.atPt x

theorem Transports.comp {g h : Space → Space} (hg : Transports g) (hh : Transports h) :
    Transports (g ∘ h) := by
  intro l
  obtain ⟨k,hk⟩ := hh l
  obtain ⟨m,hm⟩ := hg k
  exact ⟨m, fun x => (hm (h x)).trans (hk x)⟩

theorem Transports.injective {g : Space → Space} (hg : Transports g) :
    Function.Injective g := by
  intro a b he
  have H (l : Form) : l.atPt a = l.atPt b := by
    obtain ⟨k,hk⟩ := hg l
    rw [← hk a, ← hk b, he]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simpa [Form.atPt] using H ⟨1,0,0,0⟩
  · simpa [Form.atPt] using H ⟨0,1,0,0⟩
  · simpa [Form.atPt] using H ⟨0,0,1,0⟩

theorem stretch_transports {t : ℝ} (ht : t ≠ 0) : Transports (stretch t) := by
  intro l
  refine ⟨⟨l.a, l.b, l.c / t, l.d⟩, ?_⟩
  intro x
  simp only [Form.atPt,stretch,← mul_assoc,div_mul_cancel₀ _ ht]

theorem horizontal_minor {e f : Space} (hz : 0 < e.2.2)
    (hne : ∀ a b : ℝ, a • e + b • f = 0 → a = 0 ∧ b = 0) :
    Stretch.crossNonzero e f := by
  by_contra h
  unfold Stretch.crossNonzero at h
  have x := not_ne_iff.mp (not_or.mp h).1
  have y := not_ne_iff.mp (not_or.mp h).2
  have he : f.2.2 • e + (-e.2.2) • f = 0 := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
    · linarith only [x]
    · linarith only [y]
    · ring
  exact hz.ne' (neg_eq_zero.mp (hne _ _ he).2)

private theorem minor_solve {x y z w : ℝ} (h : x*w - z*y ≠ 0) (a b : ℝ) :
    ∃ j k : ℝ, j*x + k*z = a ∧ j*y + k*w = b := by
  refine ⟨(a*w-b*z)/(x*w-z*y),(b*x-a*y)/(x*w-z*y),?_,?_⟩
  all_goals
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]
    ring

theorem Frame.transports (B : Frame) (n : Space)
    (rank : Stretch.crossNonzero B.e B.f)
    (he : dot3 n B.e = 0) (hf : dot3 n B.f = 0) (hu : dot3 n B.u ≠ 0) :
    Transports B.map := by
  intro l
  have base : ∃ m, dot3 m B.e = l.a ∧ dot3 m B.f = l.b := by
    rcases rank with h|h
    · obtain ⟨j,k,hj,hk⟩ := minor_solve h l.a l.b
      exact ⟨(j,0,k), by simpa [dot3] using hj, by simpa [dot3] using hk⟩
    · obtain ⟨j,k,hj,hk⟩ := minor_solve h l.a l.b
      exact ⟨(0,j,k), by simpa [dot3] using hj, by simpa [dot3] using hk⟩
  obtain ⟨m,hm,hk⟩ := base
  let d := m + ((l.c - dot3 m B.u) / dot3 n B.u) • n
  have de : dot3 d B.e = l.a := by simp [d, dot_add_left, dot_scale_left, he, hm]
  have df : dot3 d B.f = l.b := by simp [d, dot_add_left, dot_scale_left, hf, hk]
  have du : dot3 d B.u = l.c := by
    simp [d, dot_add_left, dot_scale_left, div_mul_cancel₀ _ hu]
  refine ⟨Form.ofDot d (l.d - dot3 d B.o), ?_⟩
  intro x
  rw [Form.eval_dot,B.dot,de,df,du]
  unfold Form.atPt
  ring

theorem Frame.injective (B : Frame) (n : Space) (hz : 0 < B.e.2.2)
    (hne : ∀ a b : ℝ, a • B.e + b • B.f = 0 → a = 0 ∧ b = 0)
    (he : dot3 n B.e = 0) (hf : dot3 n B.f = 0) (hu : dot3 n B.u ≠ 0) :
    Function.Injective B.map :=
  (B.transports n (horizontal_minor hz hne) he hf hu).injective


structure Rays where
  i : ℝ
  q : ℝ
  r : ℝ
  u : Space
  hi : 0 < i
  hq : i < q
  hr : 0 < r

def Rays.param (D : Rays) (L : ℝ) (hL : 0 < L) : Param :=
  ⟨D.i, D.q, D.r, L, D.hi, D.hq, D.hr, hL⟩

def Rays.frame (D : Rays) (p r s : Space) : Frame := Frame.ofRim p r s D.u

def shift (i q ρ : ℝ) (e f : Space) : Corner → Space
  | C => i • e
  | E => q • e - ρ • f
  | G => q • (e + f)
  | _ => 0

def Rays.dir (D : Rays) (e f : Space) (v : Corner) : Space :=
  if rim v then 0 else D.u + shift D.i D.q D.r e f v

@[simp] theorem Rays.dir_A (D : Rays) (e f : Space) : D.dir e f A = D.u := by
  simp [dir, rim, shift]

@[simp] theorem Rays.dir_C (D : Rays) (e f : Space) : D.dir e f C = D.u + D.i • e := by
  simp [dir, rim, shift]

@[simp] theorem Rays.dir_E (D : Rays) (e f : Space) :
    D.dir e f E = D.u + (D.q • e - D.r • f) := by
  simp [dir, rim, shift]

@[simp] theorem Rays.dir_G (D : Rays) (e f : Space) :
    D.dir e f G = D.u + D.q • (e + f) := by
  simp [dir, rim, shift]

def Rays.rational (a : Rays) : Prop :=
  ScalarQ a.i ∧ ScalarQ a.q ∧ ScalarQ a.r ∧ PointQ a.u

theorem Rays.dir_rat {a : Rays} {e f : Space}
    (ha : a.rational) (he : PointQ e) (hf : PointQ f) (v : Corner) :
    PointQ (a.dir e f v) := by
  obtain ⟨hi,hq,hr,hu⟩ := ha
  cases v
  · exact PointQ.zero
  · exact PointQ.zero
  · exact PointQ.zero
  · rw [dir_A]; exact hu
  · rw [dir_C]; exact hu.add (PointQ.smul hi he)
  · rw [dir_E]; exact hu.add ((PointQ.smul hq he).sub (PointQ.smul hr hf))
  · rw [dir_G]; exact hu.add (PointQ.smul hq (he.add hf))

def originAt (p r s : Space) : Corner → Space
  | P | A => p
  | R | C | E => r
  | S | G => s

def advance (v : Corner) : ℝ := if v = E then 1 else 0

theorem Rays.position (D : Rays) (p r s : Space) {L : ℝ} (hL : 0 < L) (v : Corner) :
    (D.frame p r s).map ((D.param L hL).point v) =
    originAt p r s v + (L + advance v) • D.dir (r-p) (s-r) v := by
  cases v <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [Frame.map, frame, Frame.ofRim, param, Param.point, originAt, advance, dir, rim, shift] <;>
    ring

theorem Rays.rim_position (D : Rays) (p r s : Space) {L : ℝ} (hL : 0 < L)
    {v : Corner} (hv : rim v) :
    (D.frame p r s).map ((D.param L hL).point v) = originAt p r s v := by
  rw [D.position p r s hL]
  simp [dir, hv]

def Param.placed (p : Param) (g : Space → Space) (f : Panel) (x : Space) : Prop :=
  ∃ v ∈ vertices f, g (p.point v) = x

theorem Param.placed_iff (p : Param) {g : Space → Space} (hg : Transports g)
    (f : Panel) (v : Corner) : p.placed g f (g (p.point v)) ↔ v ∈ vertices f := by
  constructor
  · rintro ⟨w,hw,h⟩
    rwa [← p.injective (hg.injective h)]
  · exact fun h => ⟨v,h,rfl⟩

private theorem eventually_positive (V d m : Space) (hm : m.2.2 = 0) (hV : 0 < dot3 m V) :
    ∀ᶠ s : ℝ in atTop, ∀ z : ℝ, 0 < dot3 m ((s*V.1,s*V.2.1,z) + d) := by
  refine (eventually_gt_atTop (-dot3 m d / dot3 m V)).mono ?_
  intro s hs z
  have eq : dot3 m (s*V.1,s*V.2.1,z) = s*dot3 m V := by
    simp [dot3,hm]; ring
  rw [dot_add_right,eq]
  linarith only [(div_lt_iff₀ hV).mp hs]

private theorem eventually_avoid (x y z : ℝ) (d m : Space) (hm : m.2.2 ≠ 0) :
    ∀ᶠ t : ℝ in atTop, dot3 m ((x,y,z + 1/t) + d) ≠ 0 := by
  let a := dot3 m ((x,y,z) + d)
  refine ((eventually_gt_atTop (0:ℝ)).and (eventually_gt_atTop (-m.2.2/a))).mono ?_
  rintro t ⟨ht,h⟩ heq
  have eq : a * t + m.2.2 = 0 := by
    have h₁ : dot3 m ((x,y,z + 1/t) + d) = a + m.2.2/t := by
      simp [dot3,a,div_eq_mul_inv]; ring
    rw [h₁] at heq
    have he := congrArg (fun b => b*t) heq
    simpa only [add_mul, div_mul_cancel₀ _ ht.ne', zero_mul] using he
  by_cases ha : a = 0
  · rw [ha,zero_mul,zero_add] at eq
    exact hm eq
  · exact h.ne ((div_eq_iff ha).mpr (by linarith only [eq]))

theorem rays_exist_rat {ι κ : Type*} [Finite ι] [Finite κ] (e f V n : Space)
    (H : ι → Space) (N : κ → Space) (he : 0 < e.2.2) (hf : 0 < f.2.2)
    (hn : n.2.2 = 0) (hnV : 0 < dot3 n V)
    (hH : ∀ j, (H j).2.2 = 0) (hHV : ∀ j, 0 < dot3 (H j) V)
    (hN : ∀ j, (N j).2.2 ≠ 0) (heQ : PointQ e) (hfQ : PointQ f) (hvQ : PointQ V) :
    ∃ D : Rays, D.rational ∧ (∀ v, ¬ rim v → 0 < dot3 n (D.dir e f v) ∧
      (∀ j, 0 < dot3 (H j) (D.dir e f v)) ∧ (∀ j, dot3 (N j) (D.dir e f v) ≠ 0)) ∧
      (∀ g, (D.dir e f (pair g).1).2.2 * (D.dir e f (pair g).2).2.2 < 0) := by
  let ρ := 3 * e.2.2 / f.2.2
  let d := shift 1 2 ρ e f
  let base (s z : ℝ) : Space := (s*V.1, s*V.2.1, z)
  have hs : ∀ᶠ s : ℝ in atTop, ∀ v, (∀ z, 0 < dot3 n (base s z + d v)) ∧
      ∀ j, ∀ z, 0 < dot3 (H j) (base s z + d v) :=
    eventually_all.mpr fun v => (eventually_positive V (d v) n hn hnV).and
      (eventually_all.mpr fun j => eventually_positive V (d v) (H j) (hH j) (hHV j))
  obtain ⟨s,hsQ,hs⟩ := rational_eventually hs
  have ht : ∀ᶠ t : ℝ in atTop, ∀ v, ∀ j,
      dot3 (N j) (base s (-e.2.2/2 + 1/t) + d v) ≠ 0 :=
    eventually_all.mpr fun v => eventually_all.mpr fun j =>
      eventually_avoid _ _ _ (d v) (N j) (hN j)
  obtain ⟨t,htQ,ht,hbig⟩ := rational_eventually (ht.and (eventually_gt_atTop (1 / (e.2.2/2))))
  have tpos : 0 < t := lt_trans (by positivity) hbig
  have small : 1 / t < e.2.2 / 2 := by
    rw [div_lt_iff₀ tpos]
    linarith only [(div_lt_iff₀ (by positivity : 0 < e.2.2/2)).mp hbig]
  let D : Rays := ⟨1, 2, ρ, base s (-e.2.2/2 + 1/t), by norm_num, by norm_num,
    by unfold ρ; positivity⟩
  refine ⟨D, ?_, ?_, ?_⟩
  · exact ⟨ScalarQ.one,ScalarQ.two,(ScalarQ.three.mul heQ.2.2).div hfQ.2.2,
      hsQ.mul hvQ.1,hsQ.mul hvQ.2.1,(heQ.2.2.neg.div ScalarQ.two).add (ScalarQ.one.div htQ)⟩
  · intro v hv
    rw [Rays.dir,ite_eq_right hv]
    exact ⟨(hs v).1 _,fun j => (hs v).2 j _,ht v⟩
  · have inv : 0 < 1/t := by positivity
    have a : (D.dir e f A).2.2 < 0 := by
      simp only [Rays.dir_A,D,base]; linarith
    simp only [one_div] at small inv
    have c : 0 < (D.dir e f C).2.2 := by
      simp [D,base]; linarith
    have l : (D.dir e f E).2.2 < 0 := by
      simp [D,base,ρ,div_mul_cancel₀ _ hf.ne']; linarith
    have g : 0 < (D.dir e f G).2.2 := by
      simp [D,base]; linarith
    intro j
    cases j
    · exact mul_neg_of_neg_of_pos a c
    · exact mul_neg_of_pos_of_neg c l
    · exact mul_neg_of_neg_of_pos l g
    · exact mul_neg_of_pos_of_neg g a
    · exact mul_neg_of_neg_of_pos a c
    · exact mul_neg_of_pos_of_neg c l


theorem Param.placed_support (p : Param) {g : Space → Space} (hg : Transports g)
    (f : Panel) (e : Corner × Corner) (he : e ∈ edges f) :
    ∃ l : Form, l.atPt (g (p.point e.1)) = 0 ∧ l.atPt (g (p.point e.2)) = 0 ∧
      ∀ x, p.placed g f x → x ≠ g (p.point e.1) → x ≠ g (p.point e.2) → 0 < l.atPt x := by
  obtain ⟨l,h₁,h₂,h₃⟩ := p.support f e he
  obtain ⟨k,hk⟩ := hg l
  refine ⟨k, (hk _).trans h₁, (hk _).trans h₂, ?_⟩
  rintro _ ⟨v,hv,rfl⟩ ha hb
  rw [hk]
  exact h₃ _ ⟨v,hv,rfl⟩ (ha ∘ congrArg g) (hb ∘ congrArg g)

theorem Param.placed_planar (p : Param) {g : Space → Space} (hg : Transports g)
    (f : Panel) :
    ∃ l : Form, (∀ x, p.placed g f x → l.atPt x = 0) ∧ (∃ x, l.atPt x ≠ 0) ∧
      ∀ j, j ≠ f → ∃ x, p.placed g j x ∧ l.atPt x ≠ 0 := by
  obtain ⟨l,hl⟩ := hg (p.form f.wall)
  refine ⟨l,?_,?_,?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact (hl _).trans (p.planar f ⟨v,hv,rfl⟩)
  · obtain ⟨x,hx⟩ := p.nontrivial f
    exact ⟨g x, by rw [hl]; exact hx⟩
  · intro j hj
    obtain ⟨_,⟨v,hv,rfl⟩,hx⟩ := p.distinctPlanes j f hj
    exact ⟨_, ⟨v,hv,rfl⟩, by rw [hl]; exact hx⟩

theorem Param.placed_separated (p : Param) {g : Space → Space} (hg : Transports g)
    {f j : Panel} (h : Separated (p.corners f) (p.corners j)) :
    Separated (p.placed g f) (p.placed g j) := by
  obtain ⟨l,hf,hj⟩ := h
  obtain ⟨k,hk⟩ := hg l
  refine ⟨k,?_,?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    rw [hk]
    have h := hf _ ⟨v,hv,rfl⟩
    exact ⟨h.1, fun he => ⟨v,(p.corner_iff _ _).mp (h.2 he),rfl⟩⟩
  · rintro _ ⟨v,hv,rfl⟩
    rw [hk]
    exact hj _ ⟨v,hv,rfl⟩

theorem Param.placed_proper (p : Param) {g : Space → Space} (hg : Transports g)
    (f j : Panel) (hne : f ≠ j) :
    Separated (p.placed g f) (p.placed g j) ∨ Separated (p.placed g j) (p.placed g f) :=
  (p.proper f j hne).imp (p.placed_separated hg) (p.placed_separated hg)

theorem Rays.frame_transports (D : Rays) (p r s n : Space)
    (rank : Stretch.crossNonzero (r-p) (s-r)) (hpr : dot3 n p = dot3 n r)
    (hrs : dot3 n r = dot3 n s) (hu : 0 < dot3 n D.u) :
    Transports (D.frame p r s).map := by
  apply Frame.transports _ n rank _ _ hu.ne'
  · simp only [frame,Frame.ofRim,dot_sub_right,hpr,sub_self]
  · simp only [frame,Frame.ofRim,dot_sub_right,hrs,sub_self]

def foot : Corner → Corner
  | A | P => P
  | C | E | R => R
  | G | S => S

theorem foot_rim : ∀ v, rim (foot v) := by decide

theorem foot_self : ∀ v, rim v → foot v = v := by decide

theorem origin_foot (p r s : Space) (v : Corner) :
    originAt p r s (foot v) = originAt p r s v := by cases v <;> rfl

theorem same_ray : ∀ f, ∀ v ∈ vertices f, rim v →
    ∃ a ∈ vertices f, ¬ rim a ∧ foot a = v := by decide

theorem advance_pos {L : ℝ} (hL : 0 < L) (v : Corner) : 0 < L + advance v := by
  unfold advance
  split <;> linarith

theorem Rays.position_dot (D : Rays) (p r s n : Space) {L : ℝ}
    (hL : 0 < L) (v : Corner) :
    dot3 n ((D.frame p r s).map ((D.param L hL).point v)) =
    dot3 n (originAt p r s v) + (L + advance v) * dot3 n (D.dir (r-p) (s-r) v) := by
  rw [D.position p r s hL, dot_add_right, dot_scale_right]

theorem Rays.beyond (D : Rays) (p r s n : Space) {L : ℝ} (hL : 0 < L)
    (hpr : dot3 n p = dot3 n r) (hrs : dot3 n r = dot3 n s)
    (hn : ∀ v, ¬ rim v → 0 < dot3 n (D.dir (r-p) (s-r) v)) (v : Corner) :
    if rim v then dot3 n ((D.frame p r s).map ((D.param L hL).point v)) = dot3 n p
    else dot3 n p < dot3 n ((D.frame p r s).map ((D.param L hL).point v)) := by
  have h : dot3 n (originAt p r s v) = dot3 n p := by
    cases v <;> simp only [originAt,hpr,hrs]
  split_ifs with hv
  · rwa [D.rim_position p r s hL hv]
  · rw [D.position_dot p r s n hL v,h]
    exact lt_add_of_pos_right _ (mul_pos (advance_pos hL v) (hn v hv))

theorem Rays.inside (D : Rays) (p r s n : Space) {L : ℝ} (hL : 0 < L)
    (hp : 0 < dot3 n p) (hr : 0 < dot3 n r) (hs : 0 < dot3 n s)
    (hn : ∀ v, ¬ rim v → 0 < dot3 n (D.dir (r-p) (s-r) v)) (v : Corner) :
    0 < dot3 n ((D.frame p r s).map ((D.param L hL).point v)) := by
  have h : 0 < dot3 n (originAt p r s v) := by cases v <;> assumption
  by_cases hv : rim v
  · rwa [D.rim_position p r s hL hv]
  · rw [D.position_dot p r s n hL v]
    exact add_pos h (mul_pos (advance_pos hL v) (hn v hv))

theorem Rays.nonflat (D : Rays) (p r s n : Space) {L : ℝ} (hL : 0 < L)
    (hn : ∀ v, ¬ rim v → dot3 n (D.dir (r-p) (s-r) v) ≠ 0)
    (f : Panel) {v : Corner} (hv : v ∈ vertices f) (h : rim v) :
    ∃ x, (D.param L hL).placed (D.frame p r s).map f x ∧
      dot3 n x ≠ dot3 n (originAt p r s v) := by
  obtain ⟨a,ha,ha',hva⟩ := same_ray f v hv h
  refine ⟨_,⟨a,ha,rfl⟩,?_⟩
  rw [D.position_dot p r s n hL a, ← hva, origin_foot]
  exact fun he => (mul_ne_zero (advance_pos hL a).ne' (hn a ha')) (add_eq_left.mp he)

end Flare.Sections

