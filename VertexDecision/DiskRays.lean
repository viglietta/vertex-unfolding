import VertexDecision.DiskSection
import VertexDecision.DiskArms

noncomputable section
namespace VertexDecision.DiskSection
open Flare DiskArms

structure Chart where
  O : V3
  F : ℝ
  h : ℝ
  sign : ℝ
  slope : ℝ
  μ : ℝ
  M : ℝ
  drift : ℝ
  g : V2
  positive : 0 < F
  ratio : 0 ≤ h
  orient : sign = 1 ∨ sign = -1
  off : μ ≠ 0
  big : 10000 ≤ M

namespace Chart

variable (c : Chart)

def E := c.F*(1+c.h)
def X (i : Index) := (node i).e*c.E+(node i).f*c.F
def Y (i : Index) := c.slope*c.X i + c.μ*((node i).m*c.E)
def vx (i : Index) := c.M*(node i).x/3000
def vy (i : Index) := c.drift+c.slope*c.vx i+c.μ*c.M*((node i).y+(node i).rise*c.h)/3000

def world (x y t : ℝ) : V3 :=
  (c.O.1+c.sign*x,c.O.2.1+y,c.O.2.2+t+c.g.1*(c.sign*x)+c.g.2*y)

def foot (i : Index) : V3 := c.world (c.X i) (c.Y i) 0
def rate (i : Index) : V3 := velocity c.g (c.sign*c.vx i) (c.vy i)
def point (t : ℝ) (i : Index) : V3 := c.foot i+t • c.rate i

def unitAt (t : ℝ) := c.M*t/3000
def ratioAt (t : ℝ) := c.F/c.unitAt t

def place (t : ℝ) (p : V2) : V3 :=
  c.world (c.unitAt t*p.1)
    (c.drift*t+c.slope*(c.unitAt t*p.1)+c.μ*(c.unitAt t*p.2)) t

theorem scale_pos {t : ℝ} (tp : 0 < t) : 0 < c.unitAt t := by
  have mp : 0 < c.M := by linarith only [c.big]
  unfold unitAt
  positivity

theorem ratio_pos {t : ℝ} (tp : 0 < t) : 0 < c.ratioAt t :=
  div_pos c.positive (c.scale_pos tp)

theorem sign_ne : c.sign ≠ 0 := by rcases c.orient with e|e <;> rw [e] <;> norm_num

theorem place_vertex {t : ℝ} (tp : 0 < t) (i : Index) :
    c.place t (vertex (c.ratioAt t) c.h i) = c.point t i := by
  have a := mul_div_cancel₀ c.F (c.scale_pos tp).ne'
  change c.unitAt t*c.ratioAt t = c.F at a
  have x : c.unitAt t*(vertex (c.ratioAt t) c.h i).1 = c.X i+t*c.vx i := by
    simp only [vertex,Node.xy,X,E,vx]
    have b : c.unitAt t = c.M*t/3000 := rfl
    linear_combination ((node i).e*(1+c.h)+(node i).f)*a + ((node i).x:ℝ)*b
  have y : c.unitAt t*(vertex (c.ratioAt t) c.h i).2 =
      (node i).m*c.E+c.unitAt t*((node i).y+(node i).rise*c.h) := by
    simp only [vertex,Node.xy,E]
    linear_combination (node i).m*(1+c.h)*a
  unfold place
  rw [x,y]
  apply Prod.ext
  · simp [world,point,foot,rate,velocity]
    ring
  apply Prod.ext <;> simp [world,point,foot,rate,velocity,Y,vy,unitAt] <;> ring

theorem place_linear (t r s : ℝ) (p q : V2) (eq : r+s = 1) :
    c.place t (r • p+s • q) = r • c.place t p+s • c.place t q := by
  rw [show s = 1-r by linarith only [eq]]
  apply Prod.ext
  · simp [place,world]; ring
  apply Prod.ext <;> simp [place,world] <;> ring

theorem place_injective {t : ℝ} (tp : 0 < t) : Function.Injective (c.place t) := by
  intro p q eq
  have sx := congrArg Prod.fst eq
  have sy := congrArg (fun z : V3 => z.2.1) eq
  simp only [place,world] at sx sy
  have x := mul_left_cancel₀ (c.scale_pos tp).ne'
    (mul_left_cancel₀ c.sign_ne (add_left_cancel sx))
  rw [x] at sy
  exact Prod.ext x (mul_left_cancel₀ (c.scale_pos tp).ne'
    (mul_left_cancel₀ c.off (add_left_cancel (add_left_cancel sy))))

def segmentAt (t : ℝ) (i : Index) (z : V3) :=
  ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r+s = 1 ∧ z = r • c.point t i+s • c.point t (next i)

theorem pull {t : ℝ} {i : Index} {z : V3} (tp : 0 < t) (hz : c.segmentAt t i z) :
    ∃ x, On (c.ratioAt t) c.h i x ∧ c.place t x = z := by
  obtain ⟨r,s,hr,hs,eq,rfl⟩ := hz
  refine ⟨_,⟨r,s,hr,hs,eq,rfl⟩,?_⟩
  rw [c.place_linear _ _ _ _ _ eq,c.place_vertex tp,c.place_vertex tp]

theorem proper_section {t : ℝ} {i j : Index} {z : V3} (tp : 0 < t) (ij : i ≠ j)
    (a : c.segmentAt t i z) (b : c.segmentAt t j z) :
    (next i = j ∧ z = c.point t j) ∨ (next j = i ∧ z = c.point t i) := by
  obtain ⟨x,hx,rfl⟩ := c.pull tp a
  obtain ⟨y,hy,e⟩ := c.pull tp b
  have ex := c.place_injective tp e
  subst y
  rcases simple (c.ratio_pos tp).le c.ratio ij hx hy with ⟨k,rfl⟩|⟨k,rfl⟩
  · exact .inl ⟨k,c.place_vertex tp _⟩
  · exact .inr ⟨k,c.place_vertex tp _⟩

theorem point_injective {t : ℝ} (tp : 0 < t) : Function.Injective (c.point t) := by
  intro i j eq
  rw [← c.place_vertex tp,← c.place_vertex tp] at eq
  exact injective (c.ratio_pos tp).le c.ratio (c.place_injective tp eq)

def project (p : V3) : V2 := (p.1,p.2.1)

theorem nonflat_section {t : ℝ} (tp : 0 < t) (i : Index) :
    Plane.det (project (c.point t (next i))-project (c.point t i))
      (project (c.point t (next (next i)))-project (c.point t i)) ≠ 0 := by
  have det (p q r : V2) :
      Plane.det (project (c.place t q)-project (c.place t p))
        (project (c.place t r)-project (c.place t p)) =
      c.sign*c.μ*(c.unitAt t)^2*Plane.det (q-p) (r-p) := by
    simp [project,place,world,Plane.det]
    ring
  simp only [← c.place_vertex tp,det]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero c.sign_ne c.off)
    (pow_ne_zero 2 (c.scale_pos tp).ne')) (nonflat (c.ratio_pos tp).le c.ratio i)

structure Valid (q : ℝ) : Prop where
  many : 1 ≤ q
  central : |c.drift| ≤ 3/4
  base : 100*c.M*q*|c.slope| ≤ 1
  middle : 100*c.M*q*|c.μ| * (1+c.h) ≤ 2
  shear : Correction c.M q c.g

variable {c} {q : ℝ}

set_option maxHeartbeats 1000000 in
private theorem digital : ∀ i, |(node i).x| ≤ 12000 ∧ |(node i).y| ≤ 21000 ∧
    |(node i).rise| ≤ 21000 ∧
    (((node i).x ≤ -1000 ∧ 1000 ≤ (node (next i)).x) ∨
      (1000 ≤ (node i).x ∧ (node (next i)).x ≤ -1000)) := by decide

theorem vx_max (c : Chart) (i : Index) : |c.vx i| ≤ 4*c.M := by
  have mp : 0 < c.M := by linarith only [c.big]
  have d : |((node i).x:ℝ)| ≤ 12000 := by exact_mod_cast (digital i).1
  unfold vx
  rw [abs_div,abs_mul,abs_of_pos mp,abs_of_pos (by norm_num : (0:ℝ) < 3000)]
  linarith only [mul_le_mul_of_nonneg_left d mp.le]

theorem alternating (c : Chart) (i : Index) :
    (c.sign*c.vx i ≤ -c.M/3 ∧ c.M/3 ≤ c.sign*c.vx (next i)) ∨
      (c.M/3 ≤ c.sign*c.vx i ∧ c.sign*c.vx (next i) ≤ -c.M/3) := by
  have mp : 0 < c.M := by linarith only [c.big]
  have pos (j : Index) (k : 1000 ≤ (node j).x) : c.M/3 ≤ c.vx j := by
    have z : (1000:ℝ) ≤ (node j).x := by exact_mod_cast k
    unfold vx
    linarith only [mul_le_mul_of_nonneg_left z mp.le]
  have neg (j : Index) (k : (node j).x ≤ -1000) : c.vx j ≤ -c.M/3 := by
    have z : ((node j).x:ℝ) ≤ -1000 := by exact_mod_cast k
    unfold vx
    linarith only [mul_le_mul_of_nonneg_left z mp.le]
  rcases (digital i).2.2.2 with ⟨a,b⟩|⟨a,b⟩
  · rcases c.orient with e|e
    · rw [e,one_mul,one_mul]
      exact .inl ⟨neg _ a,pos _ b⟩
    · rw [e]
      right
      constructor <;> linarith only [neg _ a,pos _ b]
  · rcases c.orient with e|e
    · rw [e,one_mul,one_mul]
      exact .inr ⟨pos _ a,neg _ b⟩
    · rw [e]
      left
      constructor <;> linarith only [pos _ a,neg _ b]

theorem Valid.drift (ok : c.Valid q) (i : Index) :
    Drift c.M q c.drift (c.sign*c.vx i) (c.vy i) := by
  have mp : 0 < c.M := by linarith only [c.big]
  have qp : 0 < q := by linarith only [ok.many]
  have y : |((node i).y:ℝ)| ≤ 21000 := by exact_mod_cast (digital i).2.1
  have r : |((node i).rise:ℝ)| ≤ 21000 := by exact_mod_cast (digital i).2.2.1
  have m : |((node i).y:ℝ)+(node i).rise*c.h| ≤ 21000*(1+c.h) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg c.ratio]
    linarith only [y,mul_le_mul_of_nonneg_right r c.ratio]
  have a : 100*q*|c.slope*c.vx i| ≤ 4 := by
    rw [abs_mul]
    linarith only [ok.base,mul_le_mul_of_nonneg_left (c.vx_max i)
      (show 0 ≤ q*|c.slope| by positivity)]
  have b : 100*q*|c.μ*c.M*((node i).y+(node i).rise*c.h)/3000| ≤ 14 := by
    rw [abs_div,abs_mul,abs_mul,abs_of_pos mp,abs_of_pos (by norm_num : (0:ℝ) < 3000)]
    linarith only [ok.middle,mul_le_mul_of_nonneg_left m
      (show 0 ≤ q*|c.μ| * c.M by positivity)]
  have dn : 5*q*|c.vy i-c.drift| ≤ 1 := by
    rw [vy,add_assoc,add_sub_cancel_left]
    linarith only [a,b,mul_le_mul_of_nonneg_left (abs_add_le (c.slope*c.vx i)
      (c.μ*c.M*((node i).y+(node i).rise*c.h)/3000)) qp.le]
  refine ⟨?_,?_,by linarith only [ok.central],dn⟩
  · rw [abs_mul,show |c.sign| = 1 by rcases c.orient with e|e <;> simp [e],one_mul]
    linarith only [mp,c.vx_max i]
  · have sum : |c.vy i| ≤ |c.vy i-c.drift| + |c.drift| := by
      simpa using abs_add_le (c.vy i-c.drift) c.drift
    linarith only [dn,sum,ok.central,mul_le_mul_of_nonneg_right ok.many
      (abs_nonneg (c.vy i-c.drift))]

theorem Valid.speed (ok : c.Valid q) (i : Index) : Speed c.M (c.rate i) :=
  drift_speed c.big ok.many ok.shear (ok.drift i)

theorem Valid.interval (ok : c.Valid q) (i : Index) :
    4*q*|(c.rate i).2.1-c.drift*(c.rate i).2.2| ≤ (c.rate i).2.2 :=
  corrected_interval c.big ok.many ok.shear (ok.drift i)

theorem Valid.near (ok : c.Valid q) {t : ℝ} (i : Index) (p : V3)
    (a : Nearby t (c.foot i) p) (b : Nearby t (c.foot (next i)) p) :
    (Left c.M t p (c.point t i) ∧ Right c.M t p (c.point t (next i))) ∨
      (Left c.M t p (c.point t (next i)) ∧ Right c.M t p (c.point t i)) := by
  rcases c.alternating i with ⟨l,r⟩|⟨r,l⟩
  · exact Or.inl ⟨⟨_,_,a,ok.speed i,rfl,l⟩,⟨_,_,b,ok.speed _,rfl,r⟩⟩
  · exact Or.inr ⟨⟨_,_,b,ok.speed _,rfl,l⟩,⟨_,_,a,ok.speed i,rfl,r⟩⟩

theorem Valid.flat (ok : c.Valid q) {t : ℝ} (tp : 0 < t) (i : Index) (p : V3)
    (a : Nearby t (c.foot i) p) (b : Nearby t (c.foot (next i)) p) :
    ∃ x y, Branches.FlatPanel p (c.point t i) (c.point t (next i))
      (DiskArms.scale t) (DiskArms.tilt c.M) x y := by
  rcases ok.near i p a b with ⟨l,r⟩|⟨l,r⟩
  · exact panel l r c.big tp
  · exact reverse_panel l r c.big tp

end Chart
end VertexDecision.DiskSection
