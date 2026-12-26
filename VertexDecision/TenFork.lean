import VertexDecision.TenShapeBox

noncomputable section
namespace VertexDecision.Ten.Fork
open Flare

structure Corners (d u v z : ℝ) : Prop where
  pos : 0 < d
  hi : d ≤ 1/10000
  left : u = 559/80*d-17/20*d*u
  right : v = 559/80*d-17/20*d*z
  bottom : z = 77/16*d-11/20*d*v
  ul : 6*d < u
  uh : u < 7*d
  vl : 6*d < v
  vh : v < 7*d
  zl : 4*d < z
  zh : z < 5*d

def U (d : ℝ) := (559/80*d)/(1+17/20*d)
def V (d : ℝ) := (559/80*d-17/20*d*(77/16*d))/(1-187/400*d^2)
def Z (d : ℝ) := 77/16*d-11/20*d*V d

theorem corners {d : ℝ} (p : 0 < d) (h : d ≤ 1/10000) :
    Corners d (U d) (V d) (Z d) := by
  have sq : d^2 ≤ 1/10000*d := by linarith only [mul_le_mul_of_nonneg_right h p.le]
  have D : 0 < 1-187/400*d^2 := by linarith only [h,sq]
  have m := mul_le_mul_of_nonneg_left sq p.le
  have l : U d = 559/80*d-17/20*d*U d := by unfold U; field_simp; ring
  have r : V d = 559/80*d-17/20*d*Z d := by
    have e : V d*(1-187/400*d^2) = 559/80*d-17/20*d*(77/16*d) :=
      div_mul_cancel₀ _ D.ne'
    unfold Z
    linarith only [e]
  have ul : 6*d < U d := by
    unfold U
    rw [lt_div_iff₀ (by positivity)]
    linarith only [sq,p]
  have uh : U d < 7*d := by
    unfold U
    rw [div_lt_iff₀ (by positivity)]
    linarith only [p,sq_nonneg d]
  have vl : 6*d < V d := by
    unfold V
    rw [lt_div_iff₀ D]
    linarith only [p,sq,m,mul_nonneg p.le (sq_nonneg d)]
  have vh : V d < 7*d := by
    unfold V
    rw [div_lt_iff₀ D]
    linarith only [p,sq,m,sq_nonneg d]
  refine ⟨p,h,l,r,rfl,ul,uh,vl,vh,?_,?_⟩ <;> unfold Z <;>
    linarith only [p,sq,mul_lt_mul_of_pos_left vl p,mul_lt_mul_of_pos_left vh p,sq_nonneg d]

theorem scaled {L : ℝ} (big : 10000 ≤ L) :
    Corners (1/L) (U (1/L)) (V (1/L)) (Z (1/L)) := by
  have lp : 0 < L := by linarith
  exact corners (by positivity) ((div_le_iff₀ lp).mpr (by linarith))

def vertex (d u v z : ℝ) : Fin 10 → V2
  | 0 => (-35/4+u,u)
  | 1 => (-3/2,33/40*d)
  | 2 => (0,0)
  | 3 => (35/4-v,z)
  | 4 => (35/4-33/40*d,29/4)
  | 5 => (35/4,35/4)
  | 6 => (35/4-99/80*d,11)
  | 7 => (-35/4+99/80*d,11)
  | 8 => (-35/4,35/4)
  | 9 => (-35/4+33/40*d,29/4)

def tile (L : ℝ) := vertex (1/L) (U (1/L)) (V (1/L)) (Z (1/L))

def plane (d : ℝ) : Fin 10 → V2 × ℝ
  | 0 => ((17/20*d,1),9/20*d)
  | 1 => ((11/20*d,1),0)
  | 2 => ((-(11/20*d),1),0)
  | 3 => ((-1,17/20*d),35/4-559/80*d)
  | 4 => ((-1,11/20*d),35/4-77/16*d)
  | 5 => ((-1,-(11/20*d)),35/4+77/16*d)
  | 6 => ((0,-1),11)
  | 7 => ((1,-(11/20*d)),35/4+77/16*d)
  | 8 => ((1,11/20*d),35/4-77/16*d)
  | 9 => ((1,17/20*d),35/4-559/80*d)

def score (d : ℝ) (i : Fin 10) (x : V2) := dot2 (plane d i).1 x + (plane d i).2

variable {d u v z : ℝ}

theorem tight (h : Corners d u v z) (i : Fin 10) :
    score d i (vertex d u v z i)=0 ∧ score d i (vertex d u v z (i+1))=0 := by
  fin_cases i <;> norm_num [score,dot2,plane,vertex,Fin.reduceFinMk,Fin.reduceAdd] <;>
    repeat' first | constructor | linarith only [h.left,h.right,h.bottom]

theorem along (h : Corners d u v z) (i : Fin 10) :
    0 < Plane.det (vertex d u v z (i+1)-vertex d u v z i) (plane d i).1 := by
  have sq := mul_le_mul_of_nonneg_left h.hi h.pos.le
  have a := mul_lt_mul_of_pos_left h.ul h.pos
  have b := mul_lt_mul_of_pos_left h.vl h.pos
  have c := mul_lt_mul_of_pos_left h.zl h.pos
  fin_cases i <;> norm_num [Plane.det,plane,vertex,Fin.reduceFinMk,Fin.reduceAdd] <;>
    linarith only [h.pos,h.hi,h.uh,h.vh,h.zh,sq,a,b,c,sq_nonneg d]

end VertexDecision.Ten.Fork
