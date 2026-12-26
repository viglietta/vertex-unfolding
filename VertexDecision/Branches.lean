import Flare.Unfolding
import Flare.Packing

noncomputable section

namespace VertexDecision.Branches
open Flare

structure Turn where
  c : ℝ
  s : ℝ
  unit : c^2+s^2 = 1

def Turn.act (R : Turn) (p : V2) : V2 :=
  (R.c*p.1-R.s*p.2, R.s*p.1+R.c*p.2)

def Turn.move (R : Turn) (o p : V2) : V2 := R.act (p-o)

theorem Turn.length (R : Turn) (p : V2) : sq2 (R.act p) = sq2 p := by
  simp only [act,sq2,dot2]
  linear_combination (p.1*p.1+p.2*p.2)*R.unit

theorem Turn.base (R : Turn) (o : V2) : R.move o o = 0 := by
  simp [move,act]

theorem Turn.diff (R : Turn) (o p q : V2) :
    R.move o p - R.move o q = R.act (p-q) := by
  apply Prod.ext <;> simp [move,act] <;> ring

theorem Turn.rigid (R : Turn) (o p q : V2) :
    sq2 (R.move o p - R.move o q) = sq2 (p-q) := by
  rw [R.diff, R.length]

theorem Turn.oriented (R : Turn) (o x p q : V2) :
    Plane.det (R.move o p - R.move o x) (R.move o q - R.move o x) =
      Plane.det (p-x) (q-x) := by
  rw [R.diff, R.diff]
  generalize p-x = u
  generalize q-x = v
  simp only [Plane.det,act]
  linear_combination (u.1*v.2-u.2*v.1)*R.unit

private theorem Turn.aim {n k r : ℝ} {a : V2}
    (np : 0 < n) (kp : 0 ≤ k) (kn : k ≤ n) (rp : 0 < r)
    (far : (20*n*r)^2 ≤ sq2 a) :
    ∃ R : Turn, ∃ h : ℝ, 10*r ≤ h ∧ R.act a = (n*h,k*h) := by
  have ap : 0 < sq2 a := lt_of_lt_of_le (by positivity) far
  let d := Real.sqrt ((n^2+k^2)*sq2 a)
  have dp : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have de : d^2 = (n^2+k^2)*sq2 a := Real.sq_sqrt (by positivity)
  let c := (n*a.1+k*a.2)/d
  let s := (k*a.1-n*a.2)/d
  have unit : c^2+s^2 = 1 := by
    unfold c s
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity), de]
    simp only [sq2,dot2]
    ring
  let h := sq2 a / d
  have hp : 0 < h := div_pos ap dp
  refine ⟨⟨c,s,unit⟩,h,?_,?_⟩
  · apply (sq_le_sq₀ (by positivity) hp.le).mp
    rw [show h = sq2 a / d from rfl, div_pow, le_div_iff₀ (by positivity),de]
    have k2 := (sq_le_sq₀ kp np.le).mpr kn
    have h1 : (10*r)^2*(n^2+k^2) ≤ sq2 a := by
      linarith only [far, mul_le_mul_of_nonneg_left k2 (sq_nonneg r),sq_nonneg (n*r)]
    rw [← mul_assoc, pow_two (sq2 a)]
    exact mul_le_mul_of_nonneg_right h1 ap.le
  · apply Prod.ext <;> simp only [act,c,s,h,sq2,dot2] <;> field_simp <;> ring

variable {b : ℕ}

def Zone (i : Fin b) : Set V2 :=
  {p | 0 ≤ p.1 ∧
    (3*((i.val:ℝ)+1)-1)*p.1 ≤ 3*((b:ℝ)+1)*p.2 ∧
    3*((b:ℝ)+1)*p.2 ≤ (3*((i.val:ℝ)+1)+1)*p.1}

theorem zone_convex (i : Fin b) : Convex ℝ (Zone i) := by
  rintro x ⟨hx,h₁,h₂⟩ y ⟨hy,h₃,h₄⟩ s t hs ht _
  constructor
  · exact add_nonneg (mul_nonneg hs hx) (mul_nonneg ht hy)
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left h₁ hs,mul_le_mul_of_nonneg_left h₃ ht]
    · linarith only [mul_le_mul_of_nonneg_left h₂ hs,mul_le_mul_of_nonneg_left h₄ ht]

theorem zone_origin (i : Fin b) : (0 : V2) ∈ Zone i := by simp [Zone]

theorem zone_forward {i : Fin b} {x : V2} (hx : x ∈ Zone i) (ne : x ≠ 0) :
    0 < x.1 := by
  obtain ⟨h,h₁,h₂⟩ := hx
  refine lt_of_le_of_ne h ?_
  intro eq
  rw [← eq,mul_zero] at h₁ h₂
  have y := (mul_eq_zero.mp (le_antisymm h₂ h₁)).resolve_left (by positivity)
  exact ne (Prod.ext eq.symm y)

theorem zone_order {i j : Fin b} {x y : V2} (ij : i < j)
    (hx : x ∈ Zone i) (hy : y ∈ Zone j) (nx : x ≠ 0) (ny : y ≠ 0) :
    0 < Plane.det x y := by
  have xp := zone_forward hx nx
  have yp := zone_forward hy ny
  have sep : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast Nat.succ_le_of_lt ij
  have big := mul_le_mul_of_nonneg_right sep (mul_pos xp yp).le
  apply pos_of_mul_pos_right (a := 3*((b:ℝ)+1)) _ (by positivity)
  unfold Plane.det
  linarith only [mul_le_mul_of_nonneg_right hx.2.2 yp.le,
    mul_le_mul_of_nonneg_left hy.2.1 xp.le, big, mul_pos xp yp]

theorem zone_shared {i j : Fin b} {x : V2} (ij : i ≠ j)
    (hx : x ∈ Zone i) (hy : x ∈ Zone j) : x = 0 := by
  by_contra ne
  have bad : 0 < Plane.det x x := by
    rcases lt_or_gt_of_ne ij with lt|gt
    · exact zone_order lt hx hy ne ne
    · exact zone_order gt hy hx ne ne
  simp [Plane.det,mul_comm] at bad

private theorem near_zone {x : V2} (i : Fin b) {r h : ℝ}
    (rp : 0 < r) (large : 10*r ≤ h)
    (dx : |x.1-((b:ℝ)+1)*h| ≤ r) (dy : |x.2-((i.val:ℝ)+1)*h| ≤ r) :
    x ∈ Zone i ∧ x ≠ 0 := by
  let n := (b:ℝ)+1
  let k := (i.val:ℝ)+1
  have np : 1 ≤ n := by unfold n; simp
  have kp : 1 ≤ k := by unfold k; simp
  have kn : k ≤ n := add_le_add_left (Nat.cast_le.mpr i.isLt.le) _
  have nr := mul_le_mul_of_nonneg_right np rp.le
  have kr := mul_le_mul_of_nonneg_right kn rp.le
  have nh := mul_le_mul_of_nonneg_left large (by linarith : 0 ≤ n)
  have x₁ := (abs_le.mp dx).1
  have x₂ := (abs_le.mp dx).2
  have y₁ := (abs_le.mp dy).1
  have y₂ := (abs_le.mp dy).2
  change -r ≤ x.1-n*h at x₁
  change x.1-n*h ≤ r at x₂
  change -r ≤ x.2-k*h at y₁
  change x.2-k*h ≤ r at y₂
  have xp : 0 < x.1 := by linarith only [x₁,nh,nr,rp]
  have k0 : 0 ≤ k := by linarith only [kp]
  have n0 : 0 ≤ n := by linarith only [np]
  refine ⟨⟨xp.le,?_,?_⟩,fun eq => xp.ne' (congrArg Prod.fst eq)⟩
  · change (3*k-1)*x.1 ≤ 3*n*x.2
    linarith only [nr,kr,nh,x₁,rp,mul_le_mul_of_nonneg_left x₂ k0,mul_le_mul_of_nonneg_left y₁ n0]
  · change 3*n*x.2 ≤ (3*k+1)*x.1
    linarith only [nr,kr,nh,x₁,rp,mul_le_mul_of_nonneg_left x₁ k0,mul_le_mul_of_nonneg_left y₂ n0]

def Region (f : V2 → V2) (B : Set V2) : Set V2 :=
  convexHull ℝ (insert 0 (f '' B))

theorem Region.body {f : V2 → V2} {B : Set V2} {p : V2} (hp : p ∈ B) :
    f p ∈ Region f B :=
  subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hp))

theorem Region.cap {R : Turn} {B : Set V2} {o a c : V2} (ha : a ∈ B) (hc : c ∈ B) :
    convexHull ℝ {R.move o o, R.move o a, R.move o c} ⊆ Region (R.move o) B := by
  apply convexHull_mono
  intro x hx
  rcases (show x = R.move o o ∨ x = R.move o a ∨ x = R.move o c from hx) with rfl|rfl|rfl
  · exact Or.inl (R.base _)
  · exact Or.inr (Set.mem_image_of_mem _ ha)
  · exact Or.inr (Set.mem_image_of_mem _ hc)

theorem fit_branch (i : Fin b) {o a : V2} {r : ℝ} {B : Set V2}
    (rp : 0 < r) (far : (20*((b:ℝ)+1)*r)^2 ≤ sq2 (a-o))
    (size : ∀ p ∈ B, sq2 (p-a) ≤ r^2) :
    ∃ R : Turn, Region (R.move o) B ⊆ Zone i ∧ (∀ p ∈ B, R.move o p ≠ 0) := by
  have kn : (i.val:ℝ)+1 ≤ (b:ℝ)+1 := add_le_add_left (Nat.cast_le.mpr i.isLt.le) _
  obtain ⟨R,h,large,aim⟩ := Turn.aim (by positivity) (by positivity) kn rp far
  have body (p : V2) (hp : p ∈ B) : R.move o p ∈ Zone i ∧ R.move o p ≠ 0 := by
    have bound := (R.rigid o p a).le.trans (size p hp)
    change R.move o a = _ at aim
    rw [aim] at bound
    simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub] at bound
    apply near_zone i rp large
    · apply abs_le_of_sq_le_sq _ rp.le
      linarith only [bound, sq_nonneg ((R.move o p).2-((i.val:ℝ)+1)*h)]
    · apply abs_le_of_sq_le_sq _ rp.le
      linarith only [bound, sq_nonneg ((R.move o p).1-((b:ℝ)+1)*h)]
  refine ⟨R, convexHull_min ?_ (zone_convex i), fun p hp => (body p hp).2⟩
  rintro x (rfl|⟨p,hp,rfl⟩)
  · exact zone_origin i
  · exact (body p hp).1

structure Placed (o : Fin b → V2) (B : Fin b → Set V2) (R : Fin b → Turn) : Prop where
  fits : ∀ i, Region ((R i).move (o i)) (B i) ⊆ Zone i
  away : ∀ i, ∀ p ∈ B i, (R i).move (o i) p ≠ 0

theorem place_branches (o a : Fin b → V2) (r : Fin b → ℝ) (B : Fin b → Set V2)
    (rp : ∀ i, 0 < r i) (far : ∀ i, (20*((b:ℝ)+1)*r i)^2 ≤ sq2 (a i-o i))
    (size : ∀ i, ∀ p ∈ B i, sq2 (p-a i) ≤ (r i)^2) :
    ∃ R : Fin b → Turn, Placed o B R := by
  choose R h using fun i => fit_branch i (rp i) (far i) (size i)
  exact ⟨R,fun i => (h i).1, fun i => (h i).2⟩

variable {o : Fin b → V2} {B : Fin b → Set V2} {R : Fin b → Turn}

theorem Placed.separate (h : Placed o B R) {i j : Fin b} (ne : i ≠ j) {p : V2}
    (a : p ∈ Region ((R i).move (o i)) (B i))
    (c : p ∈ Region ((R j).move (o j)) (B j)) : p = 0 :=
  zone_shared ne (h.fits i a) (h.fits j c)

theorem Placed.order (h : Placed o B R) {i j : Fin b} (lt : i < j) {p q : V2}
    (a : p ∈ Region ((R i).move (o i)) (B i))
    (c : q ∈ Region ((R j).move (o j)) (B j))
    (np : p ≠ 0) (nq : q ≠ 0) : 0 < Plane.det p q :=
  zone_order lt (h.fits i a) (h.fits j c) np nq

theorem Placed.excludes_parent (h : Placed o B R) {i : Fin b} {p : V2}
    (a : p ∈ Region ((R i).move (o i)) (B i)) (rear : p.1 ≤ 0) : p = 0 := by
  by_contra ne
  exact (zone_forward (h.fits i a) ne).not_ge rear

def front (a c p : V2) : ℝ := Plane.det (p-a) (c-a)

def Tri (a c p : V2) : Set V2 := convexHull ℝ {a,c,p}

structure Attached (a c w : V2) (d f : ℝ) : Prop where
  left : sq2 (w-a) = d
  right : sq2 (w-c) = f
  outer : 0 < front a c w
  beyond₁ : a.1 < w.1
  beyond₂ : c.1 < w.1

structure CapLengths (s d f : ℝ) : Prop where
  base : 0 < s
  left : 2*((s+d-f)/2)^2 < s*d
  right : 2*((s+d-f)/2-s)^2 < s*f

private def rise (e : V2) (t h : ℝ) : V2 :=
  (t*e.1+h*e.2,t*e.2-h*e.1)

private theorem rise_sq (e : V2) (t h : ℝ) :
    sq2 (rise e t h) = (t^2+h^2)*sq2 e := by
  simp only [rise,sq2,dot2]
  ring

private theorem rise_forward {e : V2} (orient : 0 < e.2)
    (flat : |e.1| ≤ e.2) {t h : ℝ} (hp : |t| < h) :
    0 < (rise e t h).1 := by
  have bound := neg_le_abs (t*e.1)
  rw [abs_mul] at bound
  have lt := mul_lt_mul_of_pos_right hp orient
  have le := mul_le_mul_of_nonneg_left flat (abs_nonneg t)
  change 0 < t*e.1+h*e.2
  linarith only [bound,lt,le]

private theorem components {s d f : ℝ} (m : CapLengths s d f) :
    ∃ t h, |t| < h ∧ |t-1| < h ∧ (t^2+h^2)*s = d ∧ ((t-1)^2+h^2)*s = f := by
  let k := (s+d-f)/2
  let t := k/s
  have sp := m.base
  have te : t*s = k := div_mul_cancel₀ k sp.ne'
  have left : 2*t^2*s < d := by
    apply lt_of_mul_lt_mul_right _ sp.le
    rw [show 2*t^2*s*s = 2*(t*s)^2 by ring, te, mul_comm d]
    exact m.left
  have right : 2*(t-1)^2*s < f := by
    apply lt_of_mul_lt_mul_right _ sp.le
    rw [show 2*(t-1)^2*s*s = 2*(t*s-s)^2 by ring,te,mul_comm f]
    exact m.right
  have positive : 0 < d/s-t^2 := by
    apply sub_pos.mpr
    exact (lt_div_iff₀ sp).mpr (by linarith only [left,mul_nonneg (sq_nonneg t) sp.le])
  let h := Real.sqrt (d/s-t^2)
  have hp : 0 < h := Real.sqrt_pos.mpr positive
  have hsq : h^2 = d/s-t^2 := Real.sq_sqrt positive.le
  have ds : (t^2+h^2)*s = d := by rw [hsq, add_sub_cancel, div_mul_cancel₀ d sp.ne']
  have fs : ((t-1)^2+h^2)*s = f := by
    unfold k at te
    linarith only [te,ds]
  refine ⟨t,h,?_,?_,ds,fs⟩
  · apply (sq_lt_sq₀ (abs_nonneg t) hp.le).mp
    rw [sq_abs]
    apply lt_of_mul_lt_mul_right _ sp.le
    linarith only [ds,left]
  · apply (sq_lt_sq₀ (abs_nonneg (t-1)) hp.le).mp
    rw [sq_abs]
    apply lt_of_mul_lt_mul_right _ sp.le
    linarith only [fs,right]

theorem attach_cap {a c : V2} {d f : ℝ}
    (orient : 0 < (c-a).2) (flat : |(c-a).1| ≤ (c-a).2)
    (m : CapLengths (sq2 (c-a)) d f) :
    ∃ w, Attached a c w d f := by
  obtain ⟨t,h,ht,hu,ds,fs⟩ := components m
  let w := a + rise (c-a) t h
  have wa : w-a = rise (c-a) t h := add_sub_cancel_left _ _
  have wc : w-c = rise (c-a) (t-1) h := by
    apply Prod.ext <;> simp [w,rise] <;> ring
  refine ⟨w,?_⟩
  constructor
  · rw [wa,rise_sq,ds]
  · rw [wc,rise_sq,fs]
  · unfold front
    rw [wa,show Plane.det (rise (c-a) t h) (c-a) = h*sq2 (c-a) by
        simp only [Plane.det,rise,sq2,dot2]; ring]
    exact mul_pos ((abs_nonneg t).trans_lt ht) m.base
  · exact sub_pos.mp (show 0 < (w-a).1 by rw [wa]; exact rise_forward orient flat ht)
  · exact sub_pos.mp (show 0 < (w-c).1 by rw [wc]; exact rise_forward orient flat hu)

theorem attach_spatial {a c : V2} {A C W : V3}
    (orient : 0 < (c-a).2) (flat : |(c-a).1| ≤ (c-a).2)
    (edge : sq2 (c-a) = sq3 (C-A))
    (m : CapLengths (sq3 (C-A)) (sq3 (W-A)) (sq3 (W-C))) :
    ∃ w, Attached a c w (sq3 (W-A)) (sq3 (W-C)) :=
  attach_cap orient flat (by rw [edge]; exact m)

private def Aff (φ : V2 → ℝ) : Prop :=
  ∀ (x y : V2) (r s : ℝ), r+s = 1 → φ (r • x+s • y) = r*φ x+s*φ y

private theorem support {S Z : Set V2} {φ : V2 → ℝ}
    (aff : Aff φ) (cv : Convex ℝ Z)
    (good : ∀ p ∈ S, 0 ≤ φ p ∧ (φ p = 0 → p ∈ Z)) :
    ∀ x ∈ convexHull ℝ S, 0 ≤ φ x ∧ (φ x = 0 → x ∈ Z) := by
  suffices Convex ℝ {x | 0 ≤ φ x ∧ (φ x = 0 → x ∈ Z)} from
    fun _ hx => convexHull_min (fun x h => good x h) this hx
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ r s hr hs eq
  change 0 ≤ φ _ ∧ (φ _ = 0 → _)
  rw [aff _ _ _ _ eq]
  have pr := mul_nonneg hr hx
  have ps := mul_nonneg hs hy
  refine ⟨add_nonneg pr ps, fun zero => ?_⟩
  rcases hr.eq_or_lt with hr|hr
  · have se : s = 1 := by linarith only [eq,hr]
    simpa [← hr,se] using (hy' (by simpa [← hr,se] using zero))
  rcases hs.eq_or_lt with hs|hs
  · have re : r = 1 := by linarith only [eq,hs]
    simpa [← hs,re] using (hx' (by simpa [← hs,re] using zero))
  exact cv (hx' ((mul_eq_zero.mp (by linarith only [pr,ps,zero] : r*φ x = 0)).resolve_left hr.ne'))
    (hy' ((mul_eq_zero.mp (by linarith only [pr,ps,zero] : s*φ y = 0)).resolve_left hs.ne'))
    hr.le hs.le eq

private theorem aff_front (a c : V2) : Aff (front a c) := by
  intro x y r s eq
  simp only [front,Plane.det,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination (a.1*c.2-a.2*c.1)*eq

private theorem aff_neg {φ : V2 → ℝ} (h : Aff φ) : Aff (fun x => -φ x) := by
  intro x y r s eq
  simp only [h _ _ _ _ eq]
  ring

private theorem aff_x (t : ℝ) : Aff (fun x => x.1-t) := by
  intro x y r s eq
  simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]
  linear_combination t*eq

private theorem front_zero (a c : V2) : front a c a = 0 ∧ front a c c = 0 := by
  simp [front,Plane.det,mul_comm]

theorem front_behind {a c p : V2}
    (pa : p.1 < a.1) (pc : p.1 < c.1) (ap : a.2 < p.2) (cp : p.2 < c.2) :
    front a c p < 0 := by
  simp only [front,Plane.det,Prod.fst_sub,Prod.snd_sub]
  linarith only [mul_neg_of_neg_of_pos (sub_neg.mpr pa) (sub_pos.mpr cp),
    mul_neg_of_pos_of_neg (sub_pos.mpr ap) (sub_neg.mpr pc)]

theorem tri_base (a c p : V2) : convexHull ℝ {a,c} ⊆ Tri a c p := by
  apply convexHull_mono
  intro x hx
  rcases (show x = a ∨ x = c from hx) with h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem cap_contact {a c w : V2} {S : Set V2}
    (out : 0 < front a c w) (aS : a ∈ S) (cS : c ∈ S)
    (panel : ∀ x ∈ S, front a c x ≤ 0) :
    Tri a c w ∩ convexHull ℝ S = convexHull ℝ {a,c} := by
  apply Set.Subset.antisymm
  · rintro x ⟨cap,body⟩
    have cap' := support (aff_front a c) (convex_convexHull ℝ ({a,c} : Set V2))
      (S := {a,c,w}) (by
        rintro p (rfl|rfl|h)
        · exact ⟨(front_zero _ _).1.ge,fun _ => subset_convexHull ℝ _ (by simp)⟩
        · exact ⟨(front_zero _ _).2.ge,fun _ => subset_convexHull ℝ _ (by simp)⟩
        · rw [Set.mem_singleton_iff] at h
          subst p
          exact ⟨out.le,fun z => False.elim (out.ne' z)⟩) x cap
    have body' := support (aff_neg (aff_front a c)) (convex_univ (𝕜 := ℝ) (E := V2))
      (S := S) (fun p h => ⟨neg_nonneg.mpr (panel p h), fun _ => trivial⟩) x body
    exact cap'.2 (le_antisymm (neg_nonneg.mp body'.1) cap'.1)
  · exact Set.subset_inter (tri_base _ _ _)
      (convexHull_mono (by
        intro x hx
        rcases (show x = a ∨ x = c from hx) with rfl|rfl
        · exact aS
        · exact cS))

theorem Attached.meets_panel {a c w p : V2} {d f : ℝ}
    (cap : Attached a c w d f) (inward : front a c p < 0) :
    Tri a c w ∩ Tri a c p = convexHull ℝ {a,c} := by
  apply cap_contact cap.outer (by simp) (by simp)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  rintro x (rfl|rfl|rfl)
  · exact (front_zero _ _).1.le
  · exact (front_zero _ _).2.le
  · exact inward.le

theorem Attached.ahead {a c w : V2} {d f t : ℝ}
    (cap : Attached a c w d f) (ha : t < a.1) (hc : t < c.1)
    {x : V2} (hx : x ∈ Tri a c w) : t < x.1 := by
  have hit := support (aff_x t) (convex_empty (𝕜 := ℝ) (E := V2)) (S := {a,c,w}) (by
    intro y hy
    have yp : t < y.1 := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
      rcases hy with rfl|rfl|rfl
      · exact ha
      · exact hc
      · exact ha.trans cap.beyond₁
    exact ⟨(sub_pos.mpr yp).le,fun z => False.elim ((sub_pos.mpr yp).ne' z)⟩) x hx
  exact sub_pos.mp (lt_of_le_of_ne hit.1 (fun z => hit.2 z.symm))

theorem Attached.behind_tip {a c w : V2} {d f : ℝ}
    (cap : Attached a c w d f) {x : V2} (hx : x ∈ Tri a c w) :
    x.1 ≤ w.1 ∧ (x.1 = w.1 → x = w) := by
  have hit := support (aff_neg (aff_x w.1)) (convex_singleton w) (S := {a,c,w}) (by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro y (rfl|rfl|rfl)
    · exact ⟨neg_nonneg.mpr (sub_nonpos.mpr cap.beyond₁.le),
        fun z => False.elim (cap.beyond₁.ne (sub_eq_zero.mp (neg_eq_zero.mp z)))⟩
    · exact ⟨neg_nonneg.mpr (sub_nonpos.mpr cap.beyond₂.le),
        fun z => False.elim (cap.beyond₂.ne (sub_eq_zero.mp (neg_eq_zero.mp z)))⟩
    · simp) x hx
  exact ⟨sub_nonpos.mp (neg_nonneg.mp hit.1),fun e => hit.2 (by simp [e])⟩

structure LongEdge (e : V3) : Prop where
  nonzero : 0 < |e.1|
  transverse : 100*|e.2.1| ≤ |e.1|
  vertical : 100*|e.2.2| ≤ |e.1|

structure HighTip (v : V3) : Prop where
  height : 0 < v.2.2
  longitudinal : 10*|v.1| ≤ v.2.2
  transverse : |v.2.1| ≤ 3*v.2.2

theorem sq3_x (u : V3) : |u.1|^2 ≤ sq3 u := by
  rw [sq_abs]
  simp only [sq3,dot3]
  linarith only [sq_nonneg u.2.1, sq_nonneg u.2.2]

theorem sq3_z (u : V3) : u.2.2^2 ≤ sq3 u := by
  simp only [sq3,dot3]
  linarith only [sq_nonneg u.1, sq_nonneg u.2.1]

theorem tip_angle {e v : V3} (base : LongEdge e) (tip : HighTip v) :
    2*dot3 e v^2 < sq3 e*sq3 v := by
  have xp := base.nonzero
  have zp := tip.height
  have xz := mul_pos xp zp
  have dot : |dot3 e v| ≤ |e.1| * v.2.2/2 := by
    unfold dot3
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add_left (abs_add_le _ _) _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos zp]
    linarith only [mul_le_mul_of_nonneg_left tip.longitudinal xp.le,
      mul_le_mul_of_nonneg_left tip.transverse (abs_nonneg e.2.1),
      mul_le_mul_of_nonneg_right base.transverse zp.le,
      mul_le_mul_of_nonneg_right base.vertical zp.le,xz]
  have low := mul_le_mul (sq3_x e) (sq3_z v) (sq_nonneg _) ((sq_nonneg _).trans (sq3_x e))
  have sq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr dot
  rw [sq_abs] at sq
  linarith only [low,sq,sq_pos_of_pos xz]

theorem spatial_lengths {A C W : V3} (base : LongEdge (C-A))
    (left : HighTip (W-A)) (right : HighTip (W-C)) :
    CapLengths (sq3 (C-A)) (sq3 (W-A)) (sq3 (W-C)) := by
  constructor
  · exact (sq_pos_of_pos base.nonzero).trans_le (sq3_x _)
  · rw [show (sq3 (C-A)+sq3 (W-A)-sq3 (W-C))/2 = dot3 (C-A) (W-A) by
      simp only [sq3,dot3,Prod.fst_sub,Prod.snd_sub]; ring]
    exact tip_angle base left
  · rw [show (sq3 (C-A)+sq3 (W-A)-sq3 (W-C))/2-sq3 (C-A) = dot3 (C-A) (W-C) by
      simp only [sq3,dot3,Prod.fst_sub,Prod.snd_sub]; ring]
    exact tip_angle base right

theorem place_capped (A C : Fin b → V3) (W : V3) (a c : Fin b → V2)
    (r : Fin b → ℝ) (B : Fin b → Set V2)
    (base : ∀ i, LongEdge (C i-A i))
    (left : ∀ i, HighTip (W-A i)) (right : ∀ i, HighTip (W-C i))
    (orient : ∀ i, 0 < (c i-a i).2) (flat : ∀ i, |(c i-a i).1| ≤ (c i-a i).2)
    (edge : ∀ i, sq2 (c i-a i) = sq3 (C i-A i))
    (rp : ∀ i, 0 < r i) (far : ∀ i, 20*((b:ℝ)+1)*r i ≤ (W-A i).2.2)
    (size : ∀ i, ∀ p ∈ B i, sq2 (p-a i) ≤ (r i)^2) :
    ∃ (o : Fin b → V2) (R : Fin b → Turn),
      (∀ i, Attached (a i) (c i) (o i) (sq3 (W-A i)) (sq3 (W-C i))) ∧ Placed o B R := by
  choose o h using fun i => attach_spatial (orient i) (flat i) (edge i)
    (spatial_lengths (base i) (left i) (right i))
  have high (i : Fin b) : (20*((b:ℝ)+1)*r i)^2 ≤ sq2 (a i-o i) := by
    rw [show sq2 (a i-o i) = sq2 (o i-a i) by
      simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub]; ring, (h i).left]
    have hi := rp i
    exact ((sq_le_sq₀ (by positivity) (left i).height.le).mpr (far i)).trans (sq3_z _)
  obtain ⟨R,placed⟩ := place_branches o a r B rp high size
  exact ⟨o,R,h,placed⟩

open Filter Topology

private theorem apart_of_line {S T : Set V2} {a c w : V2}
    (out : 0 < front a c w)
    (common : ∀ x ∈ S, x ∈ T → front a c x = 0) :
    Disjoint (interior S) (interior T) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have on := common x (interior_subset hx) (interior_subset hy)
  let v (s : ℝ) := x + s • (w-a)
  have con : Continuous v := by unfold v; fun_prop
  have atx : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 x) := by
    simpa [v] using (con.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hit : ∀ᶠ s in 𝓝[>] (0:ℝ), v s ∈ S ∩ T :=
    atx (inter_mem (mem_interior_iff_mem_nhds.mp hx) (mem_interior_iff_mem_nhds.mp hy))
  have pos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s,⟨u,t⟩,hs⟩ := (hit.and pos).exists
  have zero := common (v s) u t
  have eq : front a c (v s) = front a c x+s*front a c w := by
    simp only [v,front,Plane.det,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [zero,on,zero_add] at eq
  exact (mul_pos hs out).ne eq

theorem apart_of_point {S T : Set V2} (common : ∀ x ∈ S, x ∈ T → x = 0) :
    Disjoint (interior S) (interior T) := by
  apply apart_of_line (a := 0) (c := (0,1)) (w := (1,0)) (by simp [front,Plane.det])
  intro x h k
  rw [common x h k]
  exact (front_zero _ _).1

theorem apart_of_edge {S T : Set V2} {a c w : V2}
    (out : 0 < front a c w) (common : S ∩ T ⊆ convexHull ℝ {a,c}) :
    Disjoint (interior S) (interior T) := by
  apply apart_of_line out
  have cv : Convex ℝ {p | front a c p = 0} := by
    intro x hx y hy r s _ _ eq
    change front a c x = 0 at hx
    change front a c y = 0 at hy
    change front a c _ = 0
    rw [aff_front _ _ _ _ _ _ eq,hx,hy]
    ring
  have sub : ({a,c} : Set V2) ⊆ {p | front a c p = 0} := by
    intro x hx
    rcases (show x = a ∨ x = c from hx) with rfl|rfl
    · exact (front_zero _ _).1
    · exact (front_zero _ _).2
  exact fun x h k => convexHull_min sub cv (common ⟨h,k⟩)

theorem Turn.injective (R : Turn) (o : V2) : Function.Injective (R.move o) := by
  intro x y eq
  have d := R.rigid o x y
  rw [eq,sub_self] at d
  simp only [sq2,dot2,Prod.fst_zero,Prod.snd_zero,Prod.fst_sub,Prod.snd_sub] at d
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linarith only [d,sq_nonneg (x.1-y.1),sq_nonneg (x.2-y.2)]
  · apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linarith only [d,sq_nonneg (x.1-y.1),sq_nonneg (x.2-y.2)]

theorem Turn.affine (R : Turn) (o x y : V2) (r s : ℝ) (eq : r+s = 1) :
    R.move o (r • x+s • y) = r • R.move o x+s • R.move o y := by
  rw [show s = 1-r by linarith only [eq]]
  apply Prod.ext <;> simp [move,act] <;> ring

theorem Turn.hull (R : Turn) (o : V2) (S : Set V2) :
    convexHull ℝ (R.move o '' S) = R.move o '' convexHull ℝ S := by
  apply Set.Subset.antisymm
  · apply convexHull_min (Set.image_mono (subset_convexHull ℝ S))
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ r s hr hs eq
    exact ⟨_,convex_convexHull ℝ S hx hy hr hs eq,R.affine _ _ _ _ _ eq⟩
  · have sub : S ⊆ R.move o ⁻¹' convexHull ℝ (R.move o '' S) :=
      fun _ h => subset_convexHull _ _ (Set.mem_image_of_mem _ h)
    have cv : Convex ℝ (R.move o ⁻¹' convexHull ℝ (R.move o '' S)) := by
      intro x hx y hy r s hr hs eq
      rw [Set.mem_preimage,R.affine _ _ _ _ _ eq]
      exact convex_convexHull ℝ _ hx hy hr hs eq
    rintro _ ⟨x,hx,rfl⟩
    exact convexHull_min sub cv hx

theorem Turn.pull {R : Turn} {o : V2} {S : Set V2} {x : V2}
    (h : R.move o x ∈ interior (R.move o '' S)) : x ∈ interior S := by
  have con : Continuous (R.move o) := by unfold move act; fun_prop
  rw [mem_interior_iff_mem_nhds] at h ⊢
  have sub : R.move o ⁻¹' (R.move o '' S) ⊆ S := by
    rintro p ⟨q,hq,eq⟩
    rwa [← R.injective o eq]
  exact mem_of_superset (con.continuousAt.preimage_mem_nhds h) sub

theorem Turn.polygons (R : Turn) (o : V2) (s : V3 → Prop) (g : V3 → V2) :
    polygon s (R.move o ∘ g) = R.move o '' polygon s g := by
  unfold polygon
  rw [← R.hull,Set.image_image]
  rfl

theorem Turn.disjoint (R : Turn) (o : V2) {S T : Set V2}
    (h : Disjoint (interior S) (interior T)) :
    Disjoint (interior (R.move o '' S)) (interior (R.move o '' T)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨p,_,rfl⟩ := interior_subset hx
  exact Set.disjoint_left.mp h (Turn.pull hx) (Turn.pull hy)

variable {F : Type} {shape : F → V3 → Prop}

def Turn.rotate (R : Turn) (o : V2) (d : Development shape) : Development shape where
  place f := R.move o ∘ d.place f
  rigid f x y hx hy := (R.rigid _ _ _).trans (d.rigid f x y hx hy)
  apart f g ne := by
    rw [R.polygons,R.polygons]
    exact R.disjoint _ (d.apart _ _ ne)
  retained := d.retained
  contact f g k := by
    obtain ⟨p,hf,hg,eq⟩ := d.contact _ _ k
    exact ⟨p,hf,hg,congrArg (R.move o) eq⟩

open Relation

def triangle (A C W : V3) (x : V3) := x = A ∨ x = C ∨ x = W

def addFace (shape : F → V3 → Prop) (A C W : V3) : Option F → V3 → Prop
  | none => triangle A C W
  | some f => shape f

private theorem sq2_swap (x y : V2) : sq2 (x-y) = sq2 (y-x) := by
  simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub]
  ring

private theorem sq3_swap (x y : V3) : sq3 (x-y) = sq3 (y-x) := by
  simp only [sq3,dot3,Prod.fst_sub,Prod.snd_sub]
  ring

theorem map_triangle {A C W : V3} {a c w : V2}
    (base : LongEdge (C-A)) (left : HighTip (W-A)) (right : HighTip (W-C))
    (edge : sq2 (c-a) = sq3 (C-A))
    (cap : Attached a c w (sq3 (W-A)) (sq3 (W-C))) :
    ∃ g : V3 → V2, g A = a ∧ g C = c ∧ g W = w ∧
      polygon (triangle A C W) g = Tri a c w ∧
      ∀ x y, triangle A C W x → triangle A C W y → sq2 (g x-g y) = sq3 (x-y) := by
  have ca : C ≠ A := by
    intro e
    have bad := base.nonzero
    simp [e] at bad
  have wa : W ≠ A := by
    intro e
    have bad := left.height
    simp [e] at bad
  have wc : W ≠ C := by
    intro e
    have bad := right.height
    simp [e] at bad
  let g := fun x : V3 => if x = A then a else if x = C then c else w
  have ga : g A = a := by simp [g]
  have gc : g C = c := by simp [g,ca]
  have gw : g W = w := by simp [g,wa,wc]
  refine ⟨g,ga,gc,gw,?_,?_⟩
  · unfold polygon Tri
    congr 1
    ext z
    simp only [Set.mem_image,Set.mem_ofPred_eq,triangle,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨p,(rfl|rfl|rfl),rfl⟩ <;> simp [ga,gc,gw]
    · rintro (rfl|rfl|rfl)
      · exact ⟨A,Or.inl rfl,ga⟩
      · exact ⟨C,Or.inr (Or.inl rfl),gc⟩
      · exact ⟨W,Or.inr (Or.inr rfl),gw⟩
  · rintro x y (rfl|rfl|rfl) (rfl|rfl|rfl) <;>
      simp only [ga,gc,gw,sub_self] <;>
      first | exact edge | exact cap.left | exact cap.right | solve | simp [sq2,sq3,dot2,dot3]
            | rw [sq2_swap,sq3_swap]; first | exact edge | exact cap.left | exact cap.right

def allJoints (shape : F → V3 → Prop) (g : F → V3 → V2)
    (rigid : ∀ f x y, shape f x → shape f y → sq2 (g f x-g f y) = sq3 (x-y))
    (apart : ∀ f h, f ≠ h → Disjoint (interior (polygon (shape f) (g f)))
      (interior (polygon (shape h) (g h)))) : Development shape where
  place := g
  rigid := rigid
  apart := apart
  retained f h := ∃ x, shape f x ∧ shape h x ∧ g f x = g h x
  contact _ _ k := k

theorem attach_development {A C W : V3} {w : V2}
    (d : Development shape) (conn : d.connected) (f : F)
    (fa : shape f A) (fc : shape f C)
    (base : LongEdge (C-A)) (left : HighTip (W-A)) (right : HighTip (W-C))
    (cap : Attached (d.place f A) (d.place f C) w (sq3 (W-A)) (sq3 (W-C)))
    (panel : ∀ x, shape f x → front (d.place f A) (d.place f C) (d.place f x) ≤ 0)
    (rear : ∀ k, k ≠ f → ∀ x, shape k x →
      (d.place k x).1 < (d.place f A).1 ∧ (d.place k x).1 < (d.place f C).1) :
    ∃ D : Development (addFace shape A C W), D.connected ∧
      (∀ k, D.place (some k) = d.place k) ∧
      D.place none A = d.place f A ∧ D.place none C = d.place f C ∧ D.place none W = w ∧
      polygon (addFace shape A C W none) (D.place none) ∩ polygon (shape f) (D.place (some f)) =
        convexHull ℝ {d.place f A,d.place f C} := by
  obtain ⟨g,ga,gc,gw,tri,rg⟩ := map_triangle base left right (d.rigid _ _ _ fc fa) cap
  have edge : polygon (triangle A C W) g ∩ polygon (shape f) (d.place f) =
      convexHull ℝ {d.place f A,d.place f C} := by
    rw [tri]
    apply cap_contact cap.outer (Set.mem_image_of_mem _ fa) (Set.mem_image_of_mem _ fc)
    rintro _ ⟨x,h,rfl⟩
    exact panel x h
  have clear (k : F) : Disjoint (interior (polygon (triangle A C W) g))
      (interior (polygon (shape k) (d.place k))) := by
    by_cases eq : k = f
    · subst k
      exact apart_of_edge cap.outer edge.le
    apply Set.disjoint_left.mpr
    intro x h j
    rw [tri] at h
    have past (t : ℝ) (low : ∀ y, shape k y → (d.place k y).1 < t) : x.1 < t := by
      have sub : d.place k '' {y | shape k y} ⊆ {z : V2 | z.1 < t} := by
        rintro _ ⟨y,p,rfl⟩
        exact low y p
      have cv : Convex ℝ {z : V2 | z.1 < t} := by
        intro p hp q hq r s hr hs eq
        change p.1 < t at hp
        change q.1 < t at hq
        change r*p.1+s*q.1 < t
        rcases hr.eq_or_lt with h|h
        · rw [← h,show s = 1 by linarith only [h,eq]]
          simpa using hq
        · linarith only [mul_lt_mul_of_pos_left hp h, mul_le_mul_of_nonneg_left hq.le hs,
            congrArg (fun y => y*t) eq]
      exact convexHull_min sub cv (interior_subset j)
    exact (lt_irrefl x.1) (cap.ahead (past _ fun y h => (rear k eq y h).1)
      (past _ fun y h => (rear k eq y h).2) (interior_subset h))
  let m : Option F → V3 → V2 := fun k => k.elim g d.place
  let D : Development (addFace shape A C W) := allJoints _ m
    (by
      rintro (_|k)
      · exact rg
      · exact d.rigid k)
    (by
      rintro (_|i) (_|j) ne
      · exact False.elim (ne rfl)
      · exact clear j
      · exact (clear i).symm
      · exact d.apart i j (fun eq => ne (congrArg _ eq)))
  have path (i j : F) : ReflTransGen D.retained (some i) (some j) :=
    ReflTransGen.lift some (fun _ _ h => d.contact _ _ h) i j (conn i j)
  have toBase : D.retained none (some f) := ⟨A,Or.inl rfl,fa,ga⟩
  have toTip : D.retained (some f) none := ⟨A,fa,Or.inl rfl,ga.symm⟩
  refine ⟨D,?_,fun _ => rfl,ga,gc,gw,edge⟩
  rintro (_|i) (_|j)
  · exact .refl
  · exact (path f j).head toBase
  · exact (path i f).tail toTip
  · exact path i j

section
variable {I : Type} {G : I → Type} {family : ∀ i, G i → V3 → Prop}

def combine (family : ∀ i : I, G i → V3 → Prop) (p : Σ i, G i) := family p.1 p.2

theorem glue (d : ∀ i, Development (family i)) (conn : ∀ i, (d i).connected)
    (port : ∀ i, G i) (W : V3)
    (hit : ∀ i, family i (port i) W) (co : ∀ i, (d i).place (port i) W = 0)
    (Z : I → Set V2) (cv : ∀ i, Convex ℝ (Z i))
    (sep : ∀ i j, i ≠ j → ∀ x ∈ Z i, x ∈ Z j → x = 0)
    (fit : ∀ i f x, family i f x → (d i).place f x ∈ Z i) :
    ∃ D : Development (combine family), D.connected ∧
      ∀ i f, D.place ⟨i,f⟩ = (d i).place f := by
  let g := fun p : Σ i, G i => (d p.1).place p.2
  have each (i : I) (f : G i) : polygon (family i f) ((d i).place f) ⊆ Z i := by
    apply convexHull_min _ (cv i)
    rintro _ ⟨p,h,rfl⟩
    exact fit i f p h
  let D : Development (combine family) := allJoints _ g
    (fun p => (d p.1).rigid _)
    (by
      rintro ⟨i,f⟩ ⟨j,k⟩ ne
      by_cases eq : i = j
      · subst j
        exact (d i).apart _ _ (fun ef => ne (congrArg (Sigma.mk i) ef))
      exact apart_of_point (fun x h l => sep i j eq x (each i f h) (each j k l)))
  have path (i : I) (f k : G i) :
      ReflTransGen D.retained ⟨i,f⟩ ⟨i,k⟩ :=
    ReflTransGen.lift (Sigma.mk i) (fun _ _ h => (d i).contact _ _ h) f k (conn i f k)
  refine ⟨D,?_,fun _ _ => rfl⟩
  rintro ⟨i,f⟩ ⟨j,k⟩
  have joint : D.retained ⟨i,port i⟩ ⟨j,port j⟩ :=
    ⟨W,hit i,hit j,(co i).trans (co j).symm⟩
  exact ((path i f (port i)).tail joint).trans (path j (port j) k)

end

section
variable {G : Fin b → Type} {family : ∀ i, G i → V3 → Prop}

def tipped (family : ∀ i : Fin b, G i → V3 → Prop) (A C : Fin b → V3) (W : V3)
    (i : Fin b) := addFace (family i) (A i) (C i) W

theorem develop_branches (d : ∀ i, Development (family i)) (conn : ∀ i, (d i).connected)
    (p : ∀ i, G i) (A C : Fin b → V3) (W : V3) (r : Fin b → ℝ)
    (pa : ∀ i, family i (p i) (A i)) (pc : ∀ i, family i (p i) (C i))
    (base : ∀ i, LongEdge (C i-A i))
    (left : ∀ i, HighTip (W-A i)) (right : ∀ i, HighTip (W-C i))
    (orient : ∀ i, 0 < ((d i).place (p i) (C i)-(d i).place (p i) (A i)).2)
    (flat : ∀ i, |((d i).place (p i) (C i)-(d i).place (p i) (A i)).1| ≤
      ((d i).place (p i) (C i)-(d i).place (p i) (A i)).2)
    (panel : ∀ i x, family i (p i) x →
      front ((d i).place (p i) (A i)) ((d i).place (p i) (C i)) ((d i).place (p i) x) ≤ 0)
    (rear : ∀ i k, k ≠ p i → ∀ x, family i k x →
      ((d i).place k x).1 < ((d i).place (p i) (A i)).1 ∧
      ((d i).place k x).1 < ((d i).place (p i) (C i)).1)
    (rp : ∀ i, 0 < r i) (far : ∀ i, 20*((b:ℝ)+1)*r i ≤ (W-A i).2.2)
    (size : ∀ i k x, family i k x →
      sq2 ((d i).place k x-(d i).place (p i) (A i)) ≤ (r i)^2) :
    ∃ D : Development (combine (tipped family A C W)), D.connected ∧
      (∀ i, D.place ⟨i,none⟩ W = 0 ∧
        D.place ⟨i,none⟩ (A i) = D.place ⟨i,some (p i)⟩ (A i) ∧
        D.place ⟨i,none⟩ (C i) = D.place ⟨i,some (p i)⟩ (C i)) ∧
      (∀ i k, polygon (tipped family A C W i k) (D.place ⟨i,k⟩) ⊆ Zone i) ∧
      ∃ (o : Fin b → V2) (R : Fin b → Turn), ∀ i k,
        D.place ⟨i,some k⟩ = (R i).move (o i) ∘ (d i).place k := by
  let a := fun i => (d i).place (p i) (A i)
  let c := fun i => (d i).place (p i) (C i)
  let B := fun i => {z : V2 | ∃ k x, family i k x ∧ (d i).place k x = z}
  have bounded (i : Fin b) : ∀ z ∈ B i, sq2 (z-a i) ≤ (r i)^2 := by
    rintro _ ⟨k,x,h,rfl⟩
    exact size i k x h
  obtain ⟨o,R,atCap,placed⟩ := place_capped A C W a c r B base left right orient flat
    (fun i => (d i).rigid _ _ _ (pc i) (pa i)) rp far bounded
  choose h env using fun i => attach_development (d i) (conn i) (p i) (pa i) (pc i)
    (base i) (left i) (right i) (atCap i) (panel i) (rear i)
  let k : ∀ i, Development (tipped family A C W i) := fun i => (R i).rotate (o i) (h i)
  have tip (i : Fin b) : (k i).place none W = 0 :=
    (congrArg ((R i).move (o i)) (env i).2.2.2.2.1).trans ((R i).base _)
  have near (i : Fin b) (f : G i) :
      (k i).place (some f) = (R i).move (o i) ∘ (d i).place f := by
    change (R i).move (o i) ∘ (h i).place (some f) = _
    rw [(env i).2.1 f]
  have ea (i : Fin b) :
      (k i).place none (A i) = (k i).place (some (p i)) (A i) := by
    rw [near]
    exact congrArg ((R i).move (o i)) (env i).2.2.1
  have ec (i : Fin b) :
      (k i).place none (C i) = (k i).place (some (p i)) (C i) := by
    rw [near]
    exact congrArg ((R i).move (o i)) (env i).2.2.2.1
  have old (i : Fin b) (f : G i) (x : V3) (hx : family i f x) :
      (k i).place (some f) x ∈ Zone i := by
    rw [near]
    exact placed.fits i (Region.body (show (d i).place f x ∈ B i from ⟨f,x,hx,rfl⟩))
  have fit (i : Fin b) (f : Option (G i)) (x : V3) (hx : tipped family A C W i f x) :
      (k i).place f x ∈ Zone i := by
    cases f with
    | some f => exact old i f x hx
    | none =>
      rcases (show x = A i ∨ x = C i ∨ x = W from hx) with rfl|rfl|rfl
      · rw [ea]
        exact old i _ _ (pa i)
      · rw [ec]
        exact old i _ _ (pc i)
      · rw [tip]
        exact zone_origin _
  obtain ⟨D,con,eq⟩ := glue k (fun i => (env i).1) (fun _ => none) W
    (fun _ => Or.inr (Or.inr rfl)) tip Zone zone_convex
    (fun _ _ ne _ hx hy => zone_shared ne hx hy) fit
  refine ⟨D,con,?_,?_,o,R,?_⟩
  · intro i
    rw [eq,eq]
    exact ⟨tip i,ea i,ec i⟩
  · intro i f
    rw [eq]
    apply convexHull_min _ (zone_convex i)
    rintro _ ⟨x,hx,rfl⟩
    exact fit i f x hx
  · intro i f
    rw [eq,near]

end
theorem apart_at {p : V2} {S T : Set V2} (common : ∀ x ∈ S, x ∈ T → x = p) :
    Disjoint (interior S) (interior T) := by
  apply apart_of_line (a := p) (c := p+(0,1)) (w := p+(1,0)) (by simp [front,Plane.det])
  intro x h k
  rw [common x h k]
  exact (front_zero _ _).1

private theorem x_upper {s : V3 → Prop} {g : V3 → V2} {t : ℝ}
    (h : ∀ y, s y → (g y).1 ≤ t) {x : V2} (hx : x ∈ polygon s g) : x.1 ≤ t := by
  have cv : Convex ℝ {z : V2 | z.1 ≤ t} := by
    intro p hp q hq r u hr hu eq
    change p.1 ≤ t at hp
    change q.1 ≤ t at hq
    change r*p.1+u*q.1 ≤ t
    linarith only [mul_le_mul_of_nonneg_left hp hr,mul_le_mul_of_nonneg_left hq hu,
      congrArg (fun y => y*t) eq]
  apply convexHull_min _ cv hx
  rintro _ ⟨y,hy,rfl⟩
  exact h y hy

section
variable {G : Type} {other : G → V3 → Prop}

theorem dock (d : Development shape) (k : Development other)
    (dc : d.connected) (kc : k.connected)
    (f : F) (g : G) (W : V3) (hf : shape f W) (hg : other g W)
    (zero : k.place g W = 0)
    (behind : ∀ i x, shape i x → (d.place i x).1 ≤ (d.place f W).1)
    (ahead : ∀ j x, x ∈ polygon (other j) (k.place j) → x.1 ≤ 0 → x = 0) :
    ∃ D : Development (Sum.elim shape other), D.connected ∧
      (∀ i, D.place (.inl i) = d.place i) ∧
      ∀ j x, D.place (.inr j) x = k.place j x+d.place f W := by
  let w := d.place f W
  let I : Turn := ⟨1,0,by norm_num⟩
  let u := I.rotate (-w) k
  have eq (x : V2) : I.move (-w) x = x+w := by
    simp [Turn.move,Turn.act,I]
    rfl
  have apart (i : F) (j : G) : Disjoint (interior (polygon (shape i) (d.place i)))
      (interior (polygon (other j) (u.place j))) := by
    apply apart_at (p := w)
    intro x hx hy
    change x ∈ polygon (other j) (I.move (-w) ∘ k.place j) at hy
    rw [I.polygons] at hy
    obtain ⟨y,h,rfl⟩ := hy
    have upper : (I.move (-w) y).1 ≤ w.1 := x_upper (behind i) hx
    rw [eq,Prod.fst_add] at upper
    rw [eq,ahead j y h (by linarith only [upper]),zero_add]
  let D : Development (Sum.elim shape other) :=
    allJoints _ (Sum.elim d.place u.place)
      (by
        rintro (i|j)
        · exact d.rigid i
        · exact u.rigid j)
      (by
        rintro (i|j) (i'|j') ne
        · exact d.apart _ _ (fun h => ne (congrArg _ h))
        · exact apart _ _
        · exact (apart _ _).symm
        · exact u.apart _ _ (fun h => ne (congrArg _ h)))
  have path (i j : F) : ReflTransGen D.retained (.inl i) (.inl j) :=
    ReflTransGen.lift Sum.inl (fun _ _ h => d.contact _ _ h) _ _ (dc i j)
  have branch (i j : G) : ReflTransGen D.retained (.inr i) (.inr j) :=
    ReflTransGen.lift Sum.inr (fun _ _ h => u.contact _ _ h) _ _ (kc i j)
  have meet : u.place g W = w := by
    change I.move (-w) (k.place g W) = w
    rw [zero,eq,zero_add]
  have inout : D.retained (.inl f) (.inr g) := ⟨W,hf,hg,meet.symm⟩
  have outin : D.retained (.inr g) (.inl f) := ⟨W,hg,hf,meet⟩
  refine ⟨D,?_,fun _ => rfl,fun j x => eq (k.place j x)⟩
  rintro (i|j) (i'|j')
  · exact path i i'
  · exact ((path i f).tail inout).trans (branch g j')
  · exact ((branch j g).tail outin).trans (path f i')
  · exact branch j j'

theorem attach_incoming {A C W : V3} (d : Development shape) (k : Development other)
    (dc : d.connected) (kc : k.connected)
    (f : F) (g : G) (fa : shape f A) (fc : shape f C)
    (base : LongEdge (C-A)) (left : HighTip (W-A)) (right : HighTip (W-C))
    (orient : 0 < (d.place f C-d.place f A).2)
    (flat : |(d.place f C-d.place f A).1| ≤ (d.place f C-d.place f A).2)
    (panel : ∀ x, shape f x → front (d.place f A) (d.place f C) (d.place f x) ≤ 0)
    (ends : ∀ x, shape f x → (d.place f x).1 ≤ (d.place f A).1 ∨
      (d.place f x).1 ≤ (d.place f C).1)
    (rear : ∀ j, j ≠ f → ∀ x, shape j x →
      (d.place j x).1 < (d.place f A).1 ∧ (d.place j x).1 < (d.place f C).1)
    (hg : other g W) (zero : k.place g W = 0)
    (ahead : ∀ j x, x ∈ polygon (other j) (k.place j) → x.1 ≤ 0 → x = 0) :
    ∃ (w : V2) (D : Development (Sum.elim (addFace shape A C W) other)),
      D.connected ∧ Attached (d.place f A) (d.place f C) w (sq3 (W-A)) (sq3 (W-C)) ∧
      (∀ i, D.place (.inl (some i)) = d.place i) ∧
      D.place (.inl none) A = d.place f A ∧ D.place (.inl none) C = d.place f C ∧
      D.place (.inl none) W = w ∧
      ∀ j x, D.place (.inr j) x = k.place j x+w := by
  obtain ⟨w,cap⟩ := attach_spatial orient flat (d.rigid _ _ _ fc fa) (spatial_lengths base left right)
  obtain ⟨u,uc,old,ea,ec,ew,_⟩ := attach_development d dc f fa fc base left right cap panel rear
  have behind (i : Option F) (x : V3) (hx : addFace shape A C W i x) :
      (u.place i x).1 ≤ (u.place none W).1 := by
    rw [ew]
    cases i with
    | none =>
      rcases (show x = A ∨ x = C ∨ x = W from hx) with rfl|rfl|rfl
      · rw [ea]
        exact cap.beyond₁.le
      · rw [ec]
        exact cap.beyond₂.le
      · rw [ew]
    | some i =>
      rw [old]
      by_cases e : i = f
      · subst i
        rcases ends x hx with a|c
        · exact a.trans cap.beyond₁.le
        · exact c.trans cap.beyond₂.le
      exact (rear i e x hx).1.le.trans cap.beyond₁.le
  obtain ⟨D,h,orig,out⟩ := dock u k uc kc none g W (Or.inr (Or.inr rfl)) hg zero behind ahead
  refine ⟨w,D,h,cap,fun i => (orig _).trans (old i),?_,?_,?_,?_⟩
  · rw [orig,ea]
  · rw [orig,ec]
  · rw [orig,ew]
  · intro j x
    rw [out,ew]

end
theorem zones_ahead {I : Type} {num : I → Fin b} {g : I → V3 → V2} {s : I → V3 → Prop}
    (fits : ∀ i, polygon (s i) (g i) ⊆ Zone (num i)) (i : I) (x : V2)
    (hx : x ∈ polygon (s i) (g i)) (low : x.1 ≤ 0) : x = 0 := by
  by_contra ne
  exact (zone_forward (fits i hx) ne).not_ge low

private theorem along {x y z : V2} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (u : sq2 (x-y) ≤ r^2) (v : sq2 (y-z) ≤ s^2) : sq2 (x-z) ≤ (r+s)^2 := by
  have gram := Plane.gram (x-y) (y-z)
  have upper := mul_le_mul u v (Plane.sq_nonneg _) (sq_nonneg _)
  have dot : dot2 (x-y) (y-z) ≤ r*s := by
    apply (le_abs_self _).trans
    apply abs_le_of_sq_le_sq _ (mul_nonneg hr hs)
    rw [mul_pow]
    linarith only [upper,gram,sq_nonneg (Plane.det (x-y) (y-z))]
  have eq : sq2 (x-z) = sq2 (x-y)+sq2 (y-z)+2*dot2 (x-y) (y-z) := by
    simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub]
    ring
  linarith only [eq,dot,u,v]

open scoped BigOperators

theorem size_from_diameters [Fintype F] (w : F → ℝ) (wp : ∀ i, 0 ≤ w i)
    (width : ∀ i x y, shape i x → shape i y → sq3 (x-y) ≤ (w i)^2)
    (d : Development shape) (conn : d.connected) {f : F} {A : V3} (fa : shape f A)
    (i : F) (x : V3) (hx : shape i x) :
    sq2 (d.place i x-d.place f A) ≤ (∑ j, w j)^2 := by
  classical
  have trace (g : F) (path : ReflTransGen d.retained f g) :
      ∃ s : Finset F, g ∈ s ∧ ∀ k ∈ s, ∀ y, shape k y →
        sq2 (d.place k y-d.place f A) ≤ (∑ j ∈ s, w j)^2 := by
    induction path with
    | refl =>
      refine ⟨{f},Finset.mem_singleton_self _,?_⟩
      intro k hk y hy
      obtain rfl := Finset.mem_singleton.mp hk
      rw [Finset.sum_singleton,d.rigid _ _ _ hy fa]
      exact width _ _ _ hy fa
    | @tail a b _ e ih =>
      obtain ⟨s,mem,bound⟩ := ih
      by_cases seen : b ∈ s
      · exact ⟨s,seen,bound⟩
      have pos : 0 ≤ ∑ j ∈ s, w j := Finset.sum_nonneg (fun j _ => wp j)
      obtain ⟨p,hp,hq,eq⟩ := d.contact a b e
      refine ⟨insert b s,Finset.mem_insert_self _ _,?_⟩
      intro k hk y hy
      rw [Finset.sum_insert seen]
      rcases Finset.mem_insert.mp hk with rfl|old
      · have prev := bound a mem p hp
        rw [eq] at prev
        exact along (wp _) pos ((d.rigid _ _ _ hy hq).le.trans (width _ _ _ hy hq)) prev
      exact (bound k old y hy).trans
        ((sq_le_sq₀ pos (add_nonneg (wp _) pos)).mpr (le_add_of_nonneg_left (wp _)))
  obtain ⟨s,mem,bound⟩ := trace i (conn f i)
  have pos : 0 ≤ ∑ j ∈ s, w j := Finset.sum_nonneg (fun j _ => wp j)
  have total : ∑ j ∈ s, w j ≤ ∑ j, w j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun j _ _ => wp j)
  exact (bound i mem x hx).trans ((sq_le_sq₀ pos (pos.trans total)).mpr total)

structure Tall (O W : V3) (T : ℝ) : Prop where
  height : 9*T ≤ 10*(W.2.2-O.2.2)
  longitudinal : 50*|W.1-O.1| ≤ T
  transverse : |W.2.1-O.2.1| ≤ 2*T

theorem high_enough (O A : V3) :
    ∀ᶠ T : ℝ in atTop, ∀ W, Tall O W T → HighTip (W-A) ∧ T/2 ≤ (W-A).2.2 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (100*|O.1-A.1|),
    eventually_ge_atTop (100*|O.2.1-A.2.1|),eventually_ge_atTop (100*|O.2.2-A.2.2|)]
    with T tp x y z
  intro W h
  have vz : 89*T ≤ 100*(W.2.2-A.2.2) := by
    linarith only [z,h.height,neg_le_abs (O.2.2-A.2.2)]
  simp only [Prod.snd_sub]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · exact (show 0 < W.2.2-A.2.2 by linarith only [vz,tp])
  · change 10*|W.1-A.1| ≤ W.2.2-A.2.2
    linarith only [tp,vz,x,h.longitudinal,abs_sub_le W.1 O.1 A.1]
  · change |W.2.1-A.2.1| ≤ 3*(W.2.2-A.2.2)
    linarith only [tp,vz,y,h.transverse,abs_sub_le W.2.1 O.2.1 A.2.1]
  · linarith only [vz,tp]

theorem uniform_height (O : V3) (A C : Fin b → V3) (r : Fin b → ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ W, Tall O W T → ∀ i,
      HighTip (W-A i) ∧ HighTip (W-C i) ∧ 20*((b:ℝ)+1)*r i ≤ (W-A i).2.2 := by
  have each : ∀ᶠ T : ℝ in atTop, ∀ i, ∀ W, Tall O W T →
      HighTip (W-A i) ∧ HighTip (W-C i) ∧ 20*((b:ℝ)+1)*r i ≤ (W-A i).2.2 := by
    apply eventually_all.mpr
    intro i
    filter_upwards [high_enough O (A i),high_enough O (C i),
      eventually_ge_atTop (40*((b:ℝ)+1)*r i)] with T a c far
    intro W h
    exact ⟨(a W h).1,(c W h).1,(show 20*((b:ℝ)+1)*r i ≤ T/2 by
      linarith only [far]).trans (a W h).2⟩
  exact each.mono (fun _ h W hw i => h i W hw)

structure Ready (d : Development shape) (f : F) (A C : V3) : Prop where
  connected : d.connected
  left : shape f A
  right : shape f C
  long : LongEdge (C-A)
  orient : 0 < (d.place f C-d.place f A).2
  flat : |(d.place f C-d.place f A).1| ≤ (d.place f C-d.place f A).2
  panel : ∀ x, shape f x → front (d.place f A) (d.place f C) (d.place f x) ≤ 0
  ends : ∀ x, shape f x → (d.place f x).1 ≤ (d.place f A).1 ∨
    (d.place f x).1 ≤ (d.place f C).1
  rear : ∀ j, j ≠ f → ∀ x, shape j x →
    (d.place j x).1 < (d.place f A).1 ∧ (d.place j x).1 < (d.place f C).1

section
variable {G : Fin b → Type} {family : ∀ i, G i → V3 → Prop}

def diskShape (shape : F → V3 → Prop) (family : ∀ i : Fin b, G i → V3 → Prop)
    (P Q : V3) (A C : Fin b → V3) (W : V3) :=
  Sum.elim (addFace shape P Q W) (combine (tipped family A C W))

theorem mount_disk_at [∀ i, Fintype (G i)] (pos : 0 < b)
    (P Q : V3) (A C : Fin b → V3) (f : F) (p : ∀ i, G i)
    (w : ∀ i, G i → ℝ) (wp : ∀ i j, 0 ≤ w i j)
    (width : ∀ i j x y, family i j x → family i j y → sq3 (x-y) ≤ (w i j)^2)
    (W : V3) (large : ∀ i, HighTip (W-A i) ∧ HighTip (W-C i) ∧
      20*((b:ℝ)+1)*(1+∑ j, w i j) ≤ (W-A i).2.2)
    (left : HighTip (W-P)) (right : HighTip (W-Q)) :
      ∀ d : Development shape, Ready d f P Q →
      ∀ u : ∀ i, Development (family i), (∀ i, Ready (u i) (p i) (A i) (C i)) →
      ∃ (z : V2) (D : Development (diskShape shape family P Q A C W)),
        D.connected ∧ Attached (d.place f P) (d.place f Q) z (sq3 (W-P)) (sq3 (W-Q)) ∧
        (∀ j, D.place (.inl (some j)) = d.place j) ∧
        D.place (.inl none) P = d.place f P ∧ D.place (.inl none) Q = d.place f Q ∧
        D.place (.inl none) W = z ∧
        (∀ i, D.place (.inr ⟨i,none⟩) W = z ∧
          D.place (.inr ⟨i,none⟩) (A i) = D.place (.inr ⟨i,some (p i)⟩) (A i) ∧
          D.place (.inr ⟨i,none⟩) (C i) = D.place (.inr ⟨i,some (p i)⟩) (C i)) ∧
        (∀ i j x, x ∈ polygon (tipped family A C W i j) (D.place (.inr ⟨i,j⟩)) →
          x-z ∈ Zone i) ∧
        ∃ (o : Fin b → V2) (R : Fin b → Turn), ∀ i j x,
          D.place (.inr ⟨i,some j⟩) x = (R i).move (o i) ((u i).place j x)+z := by
  let r := fun i => 1+∑ j, w i j
  have total (i : Fin b) : 0 ≤ ∑ j, w i j := Finset.sum_nonneg (fun j _ => wp i j)
  have rp (i : Fin b) : 0 < r i := add_pos_of_pos_of_nonneg zero_lt_one (total i)

  intro d de u ready
  have size (i : Fin b) (j : G i) (x : V3) (hx : family i j x) :
      sq2 ((u i).place j x-(u i).place (p i) (A i)) ≤ (r i)^2 :=
    (size_from_diameters (w i) (wp i) (width i) (u i) (ready i).connected
      (ready i).left j x hx).trans ((sq_le_sq₀ (total i) (rp i).le).mpr
        (le_add_of_nonneg_left zero_le_one))
  obtain ⟨k,kc,tips,fits,o,R,old⟩ := develop_branches u (fun i => (ready i).connected)
    p A C W r (fun i => (ready i).left) (fun i => (ready i).right)
    (fun i => (ready i).long) (fun i => (large i).1) (fun i => (large i).2.1)
    (fun i => (ready i).orient) (fun i => (ready i).flat) (fun i => (ready i).panel)
    (fun i => (ready i).rear) rp (fun i => (large i).2.2) size
  let i₀ : Fin b := ⟨0,pos⟩
  have forward (j : Σ i, Option (G i)) (x : V2)
      (hx : x ∈ polygon (combine (tipped family A C W) j) (k.place j)) (h : x.1 ≤ 0) :
      x = 0 := by
    by_contra ne
    exact (zone_forward (fits j.1 j.2 hx) ne).not_ge h
  obtain ⟨z,D,h,cap,preserve,first,last,top,shift⟩ :=
    attach_incoming d k de.connected kc f ⟨i₀,none⟩ de.left de.right de.long
      left right de.orient de.flat de.panel de.ends de.rear
      (Or.inr (Or.inr rfl)) (tips i₀).1 forward
  refine ⟨z,D,h,cap,preserve,first,last,top,?_,?_,o,R,?_⟩
  · intro i
    simp only [shift,(tips i).1,(tips i).2.1,(tips i).2.2,zero_add, and_self]
  · intro i j x hx
    let I : Turn := ⟨1,0,by norm_num⟩
    have eq (y : V2) : I.move (-z) y = y+z := by
      simp [Turn.move,Turn.act,I]
      rfl
    have tr : D.place (.inr ⟨i,j⟩) = I.move (-z) ∘ k.place ⟨i,j⟩ := by
      funext y
      rw [shift,Function.comp_apply,eq]
    rw [tr,I.polygons] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    rw [eq,add_sub_cancel_right]
    exact fits i j hy
  · intro i j x
    rw [shift,old]
    rfl

theorem mount_disk [∀ i, Fintype (G i)] (pos : 0 < b)
    (O P Q : V3) (A C : Fin b → V3) (f : F) (p : ∀ i, G i)
    (w : ∀ i, G i → ℝ) (wp : ∀ i j, 0 ≤ w i j)
    (width : ∀ i j x y, family i j x → family i j y → sq3 (x-y) ≤ (w i j)^2) :
    ∀ᶠ T : ℝ in atTop, ∀ W, Tall O W T →
      ∀ d : Development shape, Ready d f P Q →
      ∀ u : ∀ i, Development (family i), (∀ i, Ready (u i) (p i) (A i) (C i)) →
      ∃ (z : V2) (D : Development (diskShape shape family P Q A C W)),
        D.connected ∧ Attached (d.place f P) (d.place f Q) z (sq3 (W-P)) (sq3 (W-Q)) ∧
        (∀ j, D.place (.inl (some j)) = d.place j) ∧
        D.place (.inl none) P = d.place f P ∧ D.place (.inl none) Q = d.place f Q ∧
        D.place (.inl none) W = z ∧
        (∀ i, D.place (.inr ⟨i,none⟩) W = z ∧
          D.place (.inr ⟨i,none⟩) (A i) = D.place (.inr ⟨i,some (p i)⟩) (A i) ∧
          D.place (.inr ⟨i,none⟩) (C i) = D.place (.inr ⟨i,some (p i)⟩) (C i)) ∧
        (∀ i j x, x ∈ polygon (tipped family A C W i j) (D.place (.inr ⟨i,j⟩)) →
          x-z ∈ Zone i) ∧
        ∃ (o : Fin b → V2) (R : Fin b → Turn), ∀ i j x,
          D.place (.inr ⟨i,some j⟩) x = (R i).move (o i) ((u i).place j x)+z := by
  filter_upwards [uniform_height O A C (fun i => 1+∑ j, w i j),
    high_enough O P,high_enough O Q] with T large left right
  intro W tall
  exact mount_disk_at pos P Q A C f p w wp width W (large W tall)
    (left W tall).1 (right W tall).1

end

end VertexDecision.Branches
