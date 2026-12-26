import VertexDecision.FillerMount
import VertexDecision.Separation

noncomputable section
namespace VertexDecision.DiskArms
open Flare Branches

def theta (M : ℝ) := 160/M
def scale (t : ℝ) := 3*t/4
def tilt (M : ℝ) := 1/(1000*M)

variable {M t B q : ℝ} {v a p : V3}

structure Speed (M : ℝ) (v : V3) : Prop where
  long : |v.1| ≤ 5*M
  cross : |v.2.1| ≤ 1
  rise : |v.2.2-1| ≤ 1/8

structure Nearby (t : ℝ) (a p : V3) : Prop where
  x : |a.1-p.1| ≤ t/8
  y : |a.2.1-p.2.1| ≤ t/8
  z : |a.2.2-p.2.2| ≤ t/8

structure Ray (M t : ℝ) (p a : V3) : Prop where
  generated : ∃ o v : V3, Nearby t o p ∧ Speed M v ∧ a = o + t • v

structure Left (M t : ℝ) (p a : V3) : Prop where
  generated : ∃ o v : V3, Nearby t o p ∧ Speed M v ∧ a = o + t • v ∧ v.1 ≤ -M/3

structure Right (M t : ℝ) (p a : V3) : Prop where
  generated : ∃ o v : V3, Nearby t o p ∧ Speed M v ∧ a = o + t • v ∧ M/3 ≤ v.1

theorem Speed.lift (h : Speed M v) (big : 10000 ≤ M) :
    0 < v.2.2 ∧ |v.1|+|v.2.1| ≤ 20*M*v.2.2 := by
  have low : 7/8 ≤ v.2.2 := by linarith only [(abs_le.mp h.rise).1]
  have bound := mul_le_mul_of_nonneg_left low (show 0 ≤ M by linarith)
  exact ⟨by linarith, by linarith only [h.long,h.cross,big,bound]⟩

theorem theta_range (big : 10000 ≤ M) : 0 < theta M ∧ theta M ≤ 1/10 := by
  have mp : 0 < M := by linarith
  exact ⟨by unfold theta; positivity,(div_le_iff₀ mp).mpr (by linarith)⟩

theorem scale_large (big : 10000 ≤ M) (bp : 0 < B) (far : 2*M*B ≤ t) :
    200*B ≤ theta M*scale t := by
  have mp : 0 < M := by linarith only [big]
  unfold theta scale
  rw [div_mul_eq_mul_div,le_div_iff₀ mp]
  linarith only [far,mul_pos mp bp]

theorem Ray.box (h : Ray M t p a) (big : 10000 ≤ M) (tp : 0 < t) :
    |(a-p).1| ≤ 6*M*t ∧ |(a-p).2.1| ≤ 2*scale t ∧
      scale t ≤ (a-p).2.2 ∧ (a-p).2.2 ≤ 2*scale t := by
  obtain ⟨o,v,r,s,rfl⟩ := h.generated
  have x := abs_le.mp s.long
  have y := abs_le.mp s.cross
  have z := abs_le.mp s.rise
  have rx := abs_le.mp r.x
  have ry := abs_le.mp r.y
  have rz := abs_le.mp r.z
  simp only [scale,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  refine ⟨abs_le.mpr ?_,abs_le.mpr ?_,?_,?_⟩
  · constructor <;> linarith only [rx.1,rx.2,mul_le_mul_of_nonneg_left x.1 tp.le,
      mul_le_mul_of_nonneg_left x.2 tp.le,mul_le_mul_of_nonneg_right big tp.le,tp]
  · constructor <;> linarith only [ry.1,ry.2,mul_le_mul_of_nonneg_left y.1 tp.le,
      mul_le_mul_of_nonneg_left y.2 tp.le,tp]
  · linarith only [rz.1,mul_le_mul_of_nonneg_left z.1 tp.le]
  · linarith only [rz.2,mul_le_mul_of_nonneg_left z.2 tp.le,tp]

theorem Ray.extent (h : Ray M t p a) (big : 10000 ≤ M) (tp : 0 < t) :
    (tilt M)^2*sq3 (a-p) ≤ (scale t/2)^2 := by
  have mp : 0 < M := by linarith only [big]
  obtain ⟨x,y,lo,z⟩ := h.box big tp
  have aux (b : ℝ) (bound : |b| ≤ 2*scale t) : |b| ≤ 6*M*t := by
    unfold scale at bound
    linarith only [bound,mul_le_mul_of_nonneg_right big tp.le,tp]
  have xb := sq_le_sq' (abs_le.mp x).1 (abs_le.mp x).2
  have yb := sq_le_sq' (abs_le.mp (aux _ y)).1 (abs_le.mp (aux _ y)).2
  have z0 : 0 ≤ (a-p).2.2 := (show 0 ≤ scale t by unfold scale; positivity).trans lo
  have az := aux (a-p).2.2 (by rwa [abs_of_nonneg z0])
  have zb := sq_le_sq' (abs_le.mp az).1 (abs_le.mp az).2
  unfold tilt scale sq3 dot3
  rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  linarith only [xb,yb,zb,sq_nonneg (M*t)]

variable {c : V3}

theorem Left.ray (h : Left M t p a) : Ray M t p a := by
  obtain ⟨o,v,g,s,eq,_⟩ := h.generated
  exact ⟨o,v,g,s,eq⟩

theorem Right.ray (h : Right M t p a) : Ray M t p a := by
  obtain ⟨o,v,g,s,eq,_⟩ := h.generated
  exact ⟨o,v,g,s,eq⟩

theorem arms (left : Left M t p a) (right : Right M t p c)
    (big : 10000 ≤ M) (tp : 0 < t) :
    Arms (theta M) (scale t) (a-p) (c-p) := by
  obtain ⟨_,y₁,l₁,u₁⟩ := left.ray.box big tp
  obtain ⟨_,y₂,l₂,u₂⟩ := right.ray.box big tp
  have mp : 0 < M := by linarith only [big]
  refine ⟨?_,?_,⟨l₁,l₂⟩,⟨u₁,u₂⟩,y₁,y₂⟩
  · obtain ⟨o,v,r,_,rfl,neg⟩ := left.generated
    simp only [theta,scale,Prod.fst_sub,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    rw [div_mul_eq_mul_div,le_div_iff₀ mp]
    linarith only [(abs_le.mp r.x).2,mul_le_mul_of_nonneg_left neg tp.le,
      mul_le_mul_of_nonneg_right big tp.le,tp]
  · obtain ⟨o,v,r,_,rfl,pos⟩ := right.generated
    simp only [theta,scale,Prod.fst_sub,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    rw [div_mul_eq_mul_div,le_div_iff₀ mp]
    linarith only [(abs_le.mp r.x).1,mul_le_mul_of_nonneg_left pos tp.le,
      mul_le_mul_of_nonneg_right big tp.le,tp]

theorem panel (left : Left M t p a) (right : Right M t p c)
    (big : 10000 ≤ M) (tp : 0 < t) :
    ∃ x y, FlatPanel p a c (scale t) (tilt M) x y :=
  flatten_panel (arms left right big tp) (theta_range big).1 (theta_range big).2
    (by unfold scale; positivity) (left.ray.extent big tp) (right.ray.extent big tp)

theorem reverse_panel (left : Left M t p a) (right : Right M t p c)
    (big : 10000 ≤ M) (tp : 0 < t) :
    ∃ x y, FlatPanel p c a (scale t) (tilt M) x y := by
  obtain ⟨x,y,h⟩ := panel left right big tp
  exact ⟨_,_,h.swap⟩

structure Correction (M q : ℝ) (g : V2) : Prop where
  x : 1000*M*q*|g.1| ≤ 1
  y : 1000*M*q*|g.2| ≤ 1

structure Drift (M q ν x y : ℝ) : Prop where
  long : |x| ≤ 5*M
  cross : |y| ≤ 1
  central : |ν| ≤ 1
  offset : 5*q*|y-ν| ≤ 1

def velocity (g : V2) (x y : ℝ) : V3 := (x,y,1+g.1*x+g.2*y)

variable {g : V2} {ν x y : ℝ}

theorem rise_bound (big : 10000 ≤ M) (many : 1 ≤ q)
    (h : Correction M q g) (d : Drift M q ν x y) :
    1000*q*|(velocity g x y).2.2-1| ≤ 6 := by
  have qp : 0 < q := by linarith only [many]
  have yb : |y| ≤ M := by linarith only [d.cross,big]
  have upper : |(velocity g x y).2.2-1| ≤ |g.1| * |x| + |g.2| * |y| := by
    rw [show (velocity g x y).2.2-1 = g.1*x+g.2*y by simp [velocity]; ring,
      ← abs_mul,← abs_mul]
    exact abs_add_le _ _
  linarith only [mul_le_mul_of_nonneg_left upper (show 0 ≤ 1000*q by positivity),
    mul_le_mul_of_nonneg_left d.long (show 0 ≤ q*|g.1| by positivity),
    mul_le_mul_of_nonneg_left yb (show 0 ≤ q*|g.2| by positivity),h.x,h.y]

theorem drift_speed (big : 10000 ≤ M) (many : 1 ≤ q)
    (h : Correction M q g) (d : Drift M q ν x y) : Speed M (velocity g x y) := by
  refine ⟨d.long,d.cross,?_⟩
  linarith only [rise_bound big many h d,
    mul_le_mul_of_nonneg_right many (abs_nonneg ((velocity g x y).2.2-1))]

theorem corrected_interval (big : 10000 ≤ M) (many : 1 ≤ q)
    (h : Correction M q g) (d : Drift M q ν x y) :
    4*q*|y-ν*(velocity g x y).2.2| ≤ (velocity g x y).2.2 := by
  let z := (velocity g x y).2.2
  have qp : 0 < q := by linarith only [many]
  have dz : 1000*q*|z-1| ≤ 6 := rise_bound big many h d
  have lo : 7/8 ≤ z := by
    have vz : |z-1| ≤ 1/8 := (drift_speed big many h d).rise
    linarith only [(abs_le.mp vz).1]
  have u : |y-ν*z| ≤ |y-ν| + |z-1| := by
    rw [show y-ν*z = (y-ν)-ν*(z-1) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) d.central)
  change 4*q*|y-ν*z| ≤ z
  linarith only [lo,dz,d.offset,mul_le_mul_of_nonneg_left u qp.le]

def center (q i : ℝ) := (2*i-q-1)/(2*q)

theorem gap {i j u v : ℝ} (many : 1 ≤ q) (sep : i+1 ≤ j)
    (a : 20*q*|u-center q i| ≤ 1) (b : 20*q*|v-center q j| ≤ 1) :
    u+1/(4*q) < v-1/(4*q) := by
  have qp : 0 < q := by linarith only [many]
  have ci : center q i*(2*q) = 2*i-q-1 := div_mul_cancel₀ _ (by positivity)
  have cj : center q j*(2*q) = 2*j-q-1 := div_mul_cancel₀ _ (by positivity)
  have c : (1/(4*q))*(4*q) = 1 := div_mul_cancel₀ _ (by positivity)
  apply lt_of_mul_lt_mul_right _ qp.le
  linarith only [a,b,ci,cj,c,sep,mul_le_mul_of_nonneg_right (le_abs_self (u-center q i)) qp.le,
    mul_le_mul_of_nonneg_right (neg_le_abs (v-center q j)) qp.le]

theorem end_test (left : Left M t p a) (right : Right M t p c)
    (big : 10000 ≤ M) (bp : 0 < B) (far : 2*M*B ≤ t) :
    0 < scale t ∧ 200*B ≤ theta M*scale t ∧ Arms (theta M) (scale t) (a-p) (c-p) := by
  have mp : 0 < M := by linarith only [big]
  have tp : 0 < t := lt_of_lt_of_le (by positivity) far
  exact ⟨by unfold scale; positivity,scale_large big bp far,arms left right big tp⟩

end VertexDecision.DiskArms
