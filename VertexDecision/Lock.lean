import Flare.Plane

noncomputable section
namespace VertexDecision.Lock
open Flare

def det (u v : V2) : ℝ := u.1*v.2 - u.2*v.1

def Tag (u : V2) : Prop :=
  sq2 u = 1 ∧ ∃ k : ℝ, 0 ≤ k ∧ k ≤ 2 ∧
    99 * |u.1-k*u.2| ≤ 20 * (k*u.1+u.2)

def Within (u : V2) (r : ℝ) (p : V2) : Prop :=
    20 * |det u p| < 99 * dot2 u p ∧
    dot2 u p < r ∧ |det u p| < r ∧
    4 * dot2 u p + 3 * |det u p| < 5 * r

theorem tag_of_separation {u : V2} {a b : ℝ} (hu : sq2 u = 1)
    (nz : a ≠ 0 ∨ b ≠ 0)
    (left : -a ≤ 0) (right : a-2*b ≤ 0)
    (lower : 0 ≤ 20*(a*u.1+b*u.2)-99*(b*u.1-a*u.2))
    (upper : 0 ≤ 20*(a*u.1+b*u.2)+99*(b*u.1-a*u.2)) :
    Tag u := by
  have pos : 0 < b := by rcases nz with h|h <;> by_contra! hn <;> apply h <;> linarith
  refine ⟨hu,a/b,div_nonneg (by linarith) pos.le,
    (div_le_iff₀ pos).mpr (by linarith),?_⟩
  rcases le_total (u.1-a/b*u.2) 0 with h|h
  · rw [abs_of_nonpos h]
    field_simp
    linarith
  · rw [abs_of_nonneg h]
    field_simp
    linarith

theorem Tag.slope {u : V2} (hu : Tag u) : 0 < u.2 ∧ |u.1| ≤ 4*u.2 := by
  obtain ⟨hs,k,lo,hi,hk⟩ := hu
  let X := k*u.1 + u.2
  let Y := u.1 - k*u.2
  change 99 * |Y| ≤ 20 * X at hk
  have rel : |Y| ≤ 21/100 * X := by linarith [abs_nonneg Y]
  have xp : 0 ≤ X := by linarith [abs_nonneg Y]
  have pos : 0 < 1+k^2 := by positivity
  have a : (1+k^2)*u.1 = k*X+Y := by dsimp [X,Y]; ring
  have b : (1+k^2)*u.2 = X-k*Y := by dsimp [X,Y]; ring
  obtain ⟨yl,yr⟩ := abs_le.mp rel
  have ku := mul_le_mul_of_nonneg_left yr lo
  have ky := mul_le_mul_of_nonneg_right hi xp
  have kl := mul_nonneg lo xp
  have h : |u.1| ≤ 4*u.2 := by
    apply abs_le.mpr
    constructor
    · apply le_of_mul_le_mul_left _ pos
      rw [a]
      linarith
    · apply le_of_mul_le_mul_left _ pos
      rw [a]
      linarith
  refine ⟨?_,h⟩
  by_contra! no
  have z : u.2 = 0 := by linarith [abs_nonneg u.1]
  have w : u.1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg u.1])
  simp [sq2,dot2,z,w] at hs

theorem Tag.mandatory {u p : V2} {r : ℝ} (hu : Tag u) (hr : 0 < r)
    (py : 0 < p.2) (cone : 100*|p.1| ≤ p.2) (near : sq2 p < r^2) :
    Within u r p := by
  obtain ⟨uy,ux⟩ := hu.slope
  have circle : (dot2 u p)^2 + (det u p)^2 < r^2 := by
    calc
      _ = sq2 u * sq2 p := by unfold sq2 dot2 det; ring
      _ < _ := by rwa [hu.1,one_mul]
  have margin : 20*|det u p| < 99*dot2 u p := by
    have b1 : |u.1*p.1| ≤ 4*u.2*|p.1| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ux (abs_nonneg _)
    have b2 : |u.1*p.2| ≤ 4*u.2*p.2 := by
      rw [abs_mul, abs_of_pos py]
      exact mul_le_mul_of_nonneg_right ux py.le
    have b3 : |u.2*p.1| = u.2*|p.1| := by rw [abs_mul,abs_of_pos uy]
    unfold det dot2
    linarith [(abs_le.mp b1).1, mul_le_mul_of_nonneg_left cone uy.le,
      abs_sub_le (u.1*p.2) 0 (u.2*p.1), abs_sub (u.1*p.2) (u.2*p.1),
      mul_pos uy py]
  refine ⟨margin,?_,?_,?_⟩
  · by_contra! h
    nlinarith [sq_nonneg (det u p)]
  · by_contra! h
    nlinarith [sq_nonneg (dot2 u p),sq_abs (det u p)]
  · by_contra! h
    nlinarith [sq_nonneg (3*dot2 u p-4*|det u p|), sq_abs (det u p),
      mul_nonneg (sub_nonneg.mpr h) (show 0 ≤
        4*dot2 u p + 3*|det u p| + 5*r by linarith)]

structure Gap (s c d : ℝ) : Prop where
  pos : 0 < s
  small : s ≤ 1/10000
  front : 1/2 < c
  rise : 0 < d
  upper : d ≤ 4*s
  unit : c^2 + d^2 = (1+s^2)^2

def foot (s c d : ℝ) : V2 :=
  (c / (1+s^2) * c - (1+s^2), c / (1+s^2) * d)

def mid (s c d : ℝ) : V2 := ((c-(1+s^2))/2,d/2)

theorem Gap.cap {s c d : ℝ} (g : Gap s c d) : c < 1+s^2 := by
  by_contra! h
  nlinarith [g.unit, mul_pos g.rise g.rise]

theorem foot_within {s c d : ℝ} {u : V2} (g : Gap s c d) (tag : Tag u)
    (h : d < 2*s) : Within u (2*s) (foot s c d) := by
  have hc : 0 < c := by linarith [g.front]
  have hd := g.rise
  have hs := g.pos
  have hl : 0 < 1+s^2 := by positivity
  have eq : c / (1+s^2) * c - (1+s^2) = -(d^2 / (1+s^2)) := by
    field_simp
    linarith [g.unit]
  apply tag.mandatory (by positivity)
  · simp only [foot]
    positivity
  · simp only [foot,eq,abs_neg,abs_of_nonneg (show 0 ≤ d^2 / (1+s^2) by positivity)]
    field_simp
    nlinarith [g.front,g.small]
  · have exactdist : sq2 (foot s c d) = d^2 := by
      simp only [sq2, dot2, foot, eq]
      field_simp
      linear_combination g.unit
    rw [exactdist]
    nlinarith

theorem gap_min {s c d b : ℝ} {u : V2} (g : Gap s c d) (tag : Tag u)
    (length : 1 ≤ b)
    (free : ∀ t : ℝ, 0 < t → t < b → ¬ Within u (2*s) (t*c-(1+s^2),t*d)) :
    2*s ≤ d := by
  have pos : 0 < 1+s^2 := by positivity
  by_contra! h
  apply free (c/(1+s^2)) (div_pos (by linarith [g.front]) pos)
    ((div_lt_one pos).mpr g.cap |>.trans_le length)
  exact foot_within g tag h

theorem mid_within {s c d : ℝ} {u : V2} (g : Gap s c d) (tag : Tag u)
    (h : (1+s^2)*c > (1+s^2)^2 - 8*s^2) :
    Within u (2*s) (mid s c d) := by
  have hs := g.pos
  apply tag.mandatory (by positivity)
  · simp only [mid]
    linarith [g.rise]
  · simp only [mid]
    rw [abs_of_nonpos (by linarith [g.cap] : (c-(1+s^2))/2 ≤ 0)]
    have prod := mul_le_mul_of_nonneg_right g.upper g.rise.le
    have other := mul_nonneg (sub_nonneg.mpr g.cap.le)
      (show 0 ≤ c+s^2 by nlinarith [g.front])
    nlinarith [g.unit, mul_le_mul_of_nonneg_right g.small g.rise.le, g.rise]
  · simp only [sq2, dot2, mid]
    linarith [g.unit]

theorem long_within {s η : ℝ} {u : V2} (hs : 0 < s) (small : s ≤ 1/10000)
    (tiny : 0 < η) (hη : η ≤ s) (tag : Tag u) :
    Within u (2*s) (-s * η,η) := by
  apply tag.mandatory (by positivity) tiny
  · simp only [abs_mul,abs_neg,abs_of_pos hs,abs_of_pos tiny]
    nlinarith
  · simp only [sq2,dot2]
    have lt : s*η < s := by nlinarith
    nlinarith [mul_pos hs tiny, mul_pos hs hs]

def along (s x y : ℝ) := (1-s^2)*x + 2*s*y
def across (s x y : ℝ) := 2*s*x - (1-s^2)*y

structure Bearing (s x y m : ℝ) : Prop where
  pos : 0 < s
  small : s ≤ 1/10000
  unit : x^2 + y^2 = 1
  left : -s < m
  right : m ≤ s
  plus : m*(x+s*y)+(y-s*x) ≤ 0
  minus : m*(-x+s*y)+(-y-s*x) ≤ 0

variable {s x y m : ℝ}

theorem Bearing.scale (f : Bearing s x y m) :
    0 < 1-s^2 ∧ 0 < 1+s*m ∧ 0 < 1-s*m := by
  have bi := mul_le_mul_of_nonneg_left f.right f.pos.le
  have bl := mul_lt_mul_of_pos_left f.left f.pos
  have ls : s^2 < 1 := by nlinarith [f.small,f.pos]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem Bearing.x_pos (f : Bearing s x y m) : 0 < x := by
  obtain ⟨_,hp,hn⟩ := f.scale
  have sum : 0 ≤ 2*s*(1+m^2)*x := by
    linarith only [mul_nonpos_of_nonneg_of_nonpos hn.le f.plus,
      mul_nonpos_of_nonneg_of_nonpos hp.le f.minus]
  have factor : 0 < 2*s*(1+m^2) := by have := f.pos; positivity
  have hx : 0 ≤ x := nonneg_of_mul_nonneg_right sum factor
  rcases eq_or_lt_of_le hx with h | h
  · subst x
    have ha : (1+s*m)*y ≤ 0 := by linarith [f.plus]
    have hb : 0 ≤ (1-s*m)*y := by linarith [f.minus]
    have e := le_of_mul_le_mul_left (show (1+s*m)*y ≤ (1+s*m)*0 by linarith) hp
    have k := le_of_mul_le_mul_left (show (1-s*m)*0 ≤ (1-s*m)*y by linarith) hn
    nlinarith [f.unit]
  · exact h

theorem Bearing.gaps (f : Bearing s x y m) :
    0 < across s x y ∧ 0 ≤ across s x (-y) := by
  obtain ⟨a,p,n⟩ := f.scale
  have xp := f.x_pos
  have pp : 0 < 1+s^2 := by positivity
  constructor
  · apply pos_of_mul_pos_right _ p.le
    unfold across
    linarith only [mul_nonpos_of_nonneg_of_nonpos a.le f.plus,
      mul_pos (mul_pos (show 0 < s+m by linarith [f.left]) pp) xp]
  · apply nonneg_of_mul_nonneg_right _ n
    unfold across
    linarith only [mul_nonpos_of_nonneg_of_nonpos a.le f.minus,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr f.right) pp.le) xp.le]

theorem Bearing.strict (f : Bearing s x y m)
    (h : m*(-x+s*y)+(-y-s*x) < 0) : 0 < across s x (-y) := by
  obtain ⟨a,_,n⟩ := f.scale
  apply pos_of_mul_pos_right _ n.le
  unfold across
  linarith only [mul_neg_of_pos_of_neg a h,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr f.right)
      (show 0 ≤ 1+s^2 by positivity)) f.x_pos.le]

theorem Bearing.cosine (f : Bearing s x y m) : 1-s^2 ≤ x*(1+s^2) := by
  have pr := mul_nonneg f.gaps.1.le f.gaps.2
  unfold across at pr
  have bd : (1-s^2)^2 ≤ (x*(1+s^2))^2 := by
    linear_combination pr - (1-s^2)^2 * f.unit
  by_contra! h
  exact (not_lt_of_ge bd) (pow_lt_pow_left₀ h
    (mul_nonneg f.x_pos.le (by positivity)) (by norm_num))

theorem Bearing.front (f : Bearing s x y m) (strict : 0 < across s x (-y)) :
    (1+s^2)*along s x y > (1+s^2)^2 - 8*s^2 := by
  have h := f.scale.1
  have c : 0 < (1-s^2)^2-4*s^2 := by
    nlinarith [f.pos,f.small,sq_nonneg (s^2)]
  apply lt_of_mul_lt_mul_left _ h.le
  have a := mul_lt_mul_of_pos_left strict
    (show 0 < 2*s*(1+s^2) by have := f.pos; positivity)
  have b := mul_le_mul_of_nonneg_left f.cosine c.le
  unfold along across at *
  linarith only [a,b]

theorem Bearing.limits (f : Bearing s x y m) :
    x ≤ 1 ∧ 1/2 < along s x y ∧ 1/2 < along s x (-y) := by
  have xmax : x ≤ 1 := by nlinarith [f.unit,sq_nonneg y]
  have ylow : -1 ≤ y := by nlinarith [f.unit,sq_nonneg x]
  have ymax : y ≤ 1 := by nlinarith [f.unit,sq_nonneg x]
  have sl : s^2 ≤ 1/10000 := by nlinarith [f.small,f.pos]
  have z := mul_le_mul_of_nonneg_left xmax (sq_nonneg s)
  have dp := mul_le_mul_of_nonneg_left ymax f.pos.le
  have dn := mul_le_mul_of_nonneg_left ylow f.pos.le
  refine ⟨xmax,?_,?_⟩ <;> unfold along <;> linarith [f.cosine,f.small]

theorem norm_identity (s x y : ℝ) (h : x^2+y^2=1) :
    (along s x y)^2 + (across s x y)^2 = (1+s^2)^2 := by
  unfold along across
  linear_combination (1+s^2)^2 * h

theorem Bearing.upper (f : Bearing s x y m) :
    across s x y + across s x (-y) ≤ 4*s := by
  unfold across
  linarith [mul_le_mul_of_nonneg_left f.limits.1 f.pos.le]

theorem Bearing.first (f : Bearing s x y m) : Gap s (along s x y) (across s x y) :=
  ⟨f.pos, f.small, f.limits.2.1, f.gaps.1, by linarith [f.upper, f.gaps.2],
   norm_identity s x y f.unit⟩

theorem Bearing.second (f : Bearing s x y m) (h : 0 < across s x (-y)) :
    Gap s (along s x (-y)) (across s x (-y)) :=
  ⟨f.pos, f.small, f.limits.2.2, h, by linarith [f.upper, f.gaps.1],
    norm_identity s x (-y) (by linarith [f.unit])⟩

def missesLong (s c d : ℝ) (u : V2) : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 → ¬ Within u (2*s) (t*c-(1+s^2),t*d)

theorem Bearing.direct (f : Bearing s x y m) (h : m*(-x+s*y)+(-y-s*x) < 0)
    {u v : V2} (A : Tag u) (B : Tag v)
    (hu : missesLong s (along s x y) (across s x y) u)
    (hv : missesLong s (along s x (-y)) (across s x (-y)) v) :
    x = 1 ∧ y = 0 := by
  have ra := gap_min f.first A le_rfl hu
  have rb := gap_min (f.second (f.strict h)) B le_rfl hv
  unfold across at ra rb
  have hx : 1 ≤ x := by
    apply le_of_mul_le_mul_left _ f.pos
    linarith
  have xm := le_antisymm f.limits.1 hx
  exact ⟨xm, by nlinarith [f.unit]⟩

def longVector (s x y η : ℝ) : V2 :=
  ((5/4)*along s x (-y) - ((5/4)*(1+s^2)+s*η), (5/4)*across s x (-y)+η)

theorem Bearing.reverse (f : Bearing s x y m) {u v w : V2} {η : ℝ}
    (A : Tag u) (B : Tag v) (C : Tag w) (tiny : 0 < η) (hη : η ≤ s)
    (long : ¬ Within w (2*s) (longVector s x y η))
    (short : ¬ (Within u (2*s) (mid s (along s x y) (across s x y)) ∧
                 Within v (2*s) (mid s (along s x y) (across s x y)))) :
    False := by
  have strict : 0 < across s x (-y) := by
    rcases eq_or_lt_of_le f.gaps.2 with e|h
    · have a := norm_identity s x (-y) (by linarith [f.unit])
      rw [← e] at a
      have z : along s x (-y) = 1+s^2 := by
        have v := f.limits.2.2
        nlinarith [sq_nonneg s, sq_nonneg (along s x (-y)-(1+s^2))]
      apply False.elim
      apply long
      rw [longVector, z, ← e, show ((5/4 : ℝ)*(1+s^2)-((5/4)*(1+s^2)+s*η), (5/4:ℝ)*0+η)
        = (-s*η,η) by apply Prod.ext <;> simp]
      exact long_within f.pos f.small tiny hη C
    · exact h
  exact short ⟨mid_within f.first A (f.front strict),mid_within f.first B (f.front strict)⟩

def E : V2 := (1,0)
def N : V2 := (0,1)

def axis (s : ℝ) (u v : V2) := u + s • v
def shoulder (s τ η : ℝ) (u v : V2) := (1-τ) • axis s u v - η • v
def frame (s : ℝ) (u v p : V2) : V2 := (dot2 (axis s u v) p, dot2 (s • u - v) p)
def shortPoint (s : ℝ) (u v p : V2) := frame s u v (p - axis s u v)
def longPoint (s η : ℝ) (p : V2) :=
  frame s (-E) N (p - ((5/4 : ℝ) • axis s (-E) N + η • N))

structure Separated (s τ η : ℝ) (U V n : V2) : Prop where
  nz : n ≠ 0
  leftLong : 0 ≤ dot2 n (axis s (-E) N)
  leftShort : 0 ≤ dot2 n (axis s E N)
  leftCorner : 0 ≤ dot2 n (shoulder s τ η E N)
  rightLong : dot2 n (axis s (-U) V) ≤ 0
  rightShort : dot2 n (axis s U V) ≤ 0
  rightCorner : dot2 n (shoulder s τ η U V) ≤ 0

structure Clear (s η : ℝ) (U V a b w : V2) : Prop where
  left : Tag a
  right : Tag b
  third : Tag w
  leftOpp : ∀ t : ℝ, 0 < t → t < 1 →
    ¬ Within a (2*s) (shortPoint s E N (t • axis s (-U) V))
  rightOpp : ∀ t : ℝ, 0 < t → t < 1 →
    ¬ Within b (2*s) (shortPoint s U V (t • axis s (-E) N))
  overlap : ∀ p : V2, ¬ (Within a (2*s) (shortPoint s E N p) ∧
    Within b (2*s) (shortPoint s U V p))
  longOpp : ¬ Within w (2*s) (longPoint s η ((5/4 : ℝ) • axis s (-U) V))

variable {τ η : ℝ} {U V n a b w : V2}

theorem Separated.normalize (f : Separated s τ η U V n)
    (hs : 0 < s) (tr : τ < 1) (eps : 0 < η) :
    ∃ m : ℝ, -s < m ∧ m ≤ s ∧
      dot2 (m,1) (axis s (-U) V) ≤ 0 ∧ dot2 (m,1) (axis s U V) ≤ 0 ∧
      dot2 (m,1) (shoulder s τ η U V) ≤ 0 := by
  obtain ⟨nz,al,ar,t,bl,br,u⟩ := f
  simp [dot2,shoulder,axis,E,N] at al ar t
  have np : 0 < n.2 := by
    by_contra! h
    have z : n.2 = 0 := by nlinarith
    exact nz (Prod.ext (by change n.1=0; rw [z] at al ar; linarith) z)
  refine ⟨n.1/n.2,(lt_div_iff₀ np).mpr ?_,(div_le_iff₀ np).mpr (by linarith),?_⟩
  · by_contra! h
    linarith only [t,mul_pos np eps,
      mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr tr).le (show n.1 + s*n.2 ≤ 0 by linarith)]
  · have norm (z : V2) (h : dot2 n z ≤ 0) : dot2 (n.1/n.2,1) z ≤ 0 := by
      unfold dot2 at *
      simp only [one_mul]
      field_simp
      linarith
    exact ⟨norm _ bl, norm _ br, norm _ u⟩

theorem orthogonal_cases (hu : sq2 U = 1) (hv : sq2 V = 1) (orth : dot2 U V = 0) :
    U = (V.2,-V.1) ∨ U = (-V.2,V.1) := by
  simp only [sq2,dot2] at hu hv orth
  let t := U.1 * V.2 - U.2 * V.1
  have z : t^2 = 1 := by
    dsimp [t]
    linear_combination (V.1*V.1+V.2*V.2) * hu + hv - (U.1*V.1+U.2*V.2) * orth
  have e : U.1 = t*V.2 := by
    dsimp [t]
    linear_combination V.1 * orth - U.1 * hv
  have f : U.2 = -t*V.1 := by
    dsimp [t]
    linear_combination V.2 * orth - U.2 * hv
  rcases mul_eq_zero.mp (show (t-1)*(t+1) = 0 by linarith) with a|a
  · left
    rw [show t = 1 by linarith] at e f
    exact Prod.ext (by simpa using e) (by simpa using f)
  · right
    rw [show t = -1 by linarith] at e f
    exact Prod.ext (by simpa using e) (by simpa using f)

theorem Bearing.short_strict (f : Bearing s x y m)
    (tr : τ < 1) (eps : 0 < η)
    (h : dot2 (m,1) (shoulder s τ η (-x,-y) (y,-x)) ≤ 0) :
    m*(-x+s*y)+(-y-s*x) < 0 := by
  have mx : |m| ≤ s := abs_le.mpr ⟨f.left.le,f.right⟩
  have my : |y| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [f.unit,sq_nonneg x]
  have small : m*y ≤ s := calc
    m*y ≤ |m*y| := le_abs_self _
    _ = |m| * |y| := abs_mul _ _
    _ ≤ s * 1 := mul_le_mul mx my (abs_nonneg _) f.pos.le
    _ = s := mul_one _
  have high : s < x := by
    have r := mul_le_mul_of_nonneg_left f.limits.1 (sq_nonneg s)
    nlinarith [f.cosine,f.small,f.pos]
  simp [dot2,shoulder,axis] at h
  by_contra! bad
  linarith only [h,mul_pos eps (show 0 < x-m*y by linarith),
    mul_nonneg (sub_pos.mpr tr).le bad]

theorem first_coord (s x y t : ℝ) :
    shortPoint s E N (t • axis s (x,y) (y,-x)) =
      (t*along s x y-(1+s^2),t*across s x y) := by
  apply Prod.ext <;> simp [shortPoint,frame,axis,E,N,dot2,along,across] <;> ring

theorem second_coord (s x y t : ℝ) (unit : x^2+y^2=1) :
    shortPoint s (-x,-y) (y,-x) (t • axis s (-E) N) =
      (t*along s x (-y)-(1+s^2),t*across s x (-y)) := by
  apply Prod.ext <;> simp [shortPoint,frame,axis,E,N,dot2,along,across]
  · linear_combination -(1+s^2)*unit
  · ring

theorem both_coords (s x y : ℝ) (unit : x^2+y^2=1) :
    let p := (1/2 : ℝ) • (axis s E N + axis s (x,y) (y,-x))
    shortPoint s E N p = mid s (along s x y) (across s x y) ∧
    shortPoint s (x,y) (y,-x) p = mid s (along s x y) (across s x y) := by
  dsimp only
  constructor
  · apply Prod.ext <;> simp [shortPoint,frame,axis,E,N,dot2,along,across,mid] <;> ring
  · apply Prod.ext <;> simp [shortPoint,frame,axis,E,N,dot2,along,across,mid]
    · linear_combination -(1+s^2)/2*unit
    · ring

theorem long_coord (s x y η : ℝ) :
    longPoint s η ((5/4 : ℝ) • axis s (-(x,y) : V2) (y,-x)) =
      longVector s x y η := by
  apply Prod.ext <;> simp [longPoint,frame,axis,E,N,dot2,along,across,longVector] <;> ring

theorem locked (hs : 0 < s) (bound : s ≤ 1/10000) (tr : τ < 1)
    (eps : 0 < η) (tiny : η ≤ s)
    (hu : sq2 U = 1) (hv : sq2 V = 1) (orth : dot2 U V = 0)
    (sep : Separated s τ η U V n) (clear : Clear s η U V a b w) :
    U = -E ∧ V = -N := by
  obtain ⟨m,lo,hi,lg,sh,cr⟩ := sep.normalize hs tr eps
  let x := -V.2
  let y := V.1
  have eq : V = (y,-x) := Prod.ext rfl (by simp [x])
  have circle : x^2 + y^2 = 1 := by
    simp only [sq2,dot2] at hv
    dsimp [x,y]
    linarith
  rcases orthogonal_cases hu hv orth with direct|rev
  · rw [show U = (-x,-y) by simpa [x,y] using direct,eq] at lg sh cr clear
    have bearing : Bearing s x y m := by
      simp [dot2,axis] at lg sh
      exact ⟨hs,bound,circle,lo,hi,by linarith,by linarith⟩
    obtain ⟨r,t⟩ := bearing.direct (bearing.short_strict tr eps cr) clear.left clear.right
      (by
        intro u h k
        have miss := clear.leftOpp u h k
        rw [show (-((-x,-y) : V2)) = (x,y) by simp,first_coord] at miss
        exact miss)
      (by
        intro u h k
        have miss := clear.rightOpp u h k
        rw [second_coord s x y u circle] at miss
        exact miss)
    rw [show U = (-x,-y) by simpa [x,y] using direct,eq,r,t]
    simp [E,N]
  · apply False.elim
    rw [show U = (x,y) by exact rev,eq] at lg sh clear
    have bearing : Bearing s x y m := by
      simp [dot2,axis] at lg sh
      exact ⟨hs,bound,circle,lo,hi,by linarith,by linarith⟩
    apply bearing.reverse clear.left clear.right clear.third eps tiny
    · rw [← long_coord]
      exact clear.longOpp
    · obtain ⟨r,t⟩ := both_coords s x y circle
      rw [← r]
      have forbid := clear.overlap ((1/2 : ℝ) • (axis s E N + axis s (x,y) (y,-x)))
      rw [t, ← r] at forbid
      exact forbid

end VertexDecision.Lock
