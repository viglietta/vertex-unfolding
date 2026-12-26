import VertexDecision.RetreatCircle

noncomputable section
namespace VertexDecision.Retreat
open Flare Branches Filter Topology

variable {u v : V2} {δ : ℝ}

def aim (u v : V2) : V2 := (dot2 u v / sq2 u,Plane.det u v / sq2 u)

def near (δ : ℝ) (a : Turn) := 99/100 ≤ a.c ∧ |a.s| < δ

def rel (a b : Turn) : Turn where
  c := a.c*b.c + a.s*b.s
  s := a.c*b.s - a.s*b.c
  unit := by linear_combination (b.c^2+b.s^2)*a.unit + b.unit

def undo (a : Turn) : Turn := ⟨a.c,-a.s,by rw [neg_sq,a.unit]⟩

theorem rel_action (a b : Turn) (x : V2) : a.act ((rel a b).act x) = b.act x := by
  apply Prod.ext <;> simp only [Turn.act,rel]
  · linear_combination (b.c*x.1-b.s*x.2)*a.unit
  linear_combination (b.s*x.1+b.c*x.2)*a.unit

theorem undo_action (a : Turn) (x : V2) : a.act ((undo a).act x) = x := by
  apply Prod.ext <;> simp only [Turn.act,undo]
  · linear_combination x.1*a.unit
  linear_combination x.2*a.unit

theorem rel_small {a b : Turn} (ha : 999/1000 ≤ a.c) (hb : 999/1000 ≤ b.c)
    (sa : |a.s| < δ/3) (sb : |b.s| < δ/3) : near δ (rel a b) := by
  have ca : |a.c| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [a.unit,sq_nonneg a.s]
  have cb : |b.c| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [b.unit,sq_nonneg b.s]
  refine ⟨?_,?_⟩
  · change 99/100 ≤ a.c*b.c+a.s*b.s
    have r := mul_le_mul ha hb (by norm_num) (by linarith)
    nlinarith only [r,a.unit,b.unit,ha,hb,sq_nonneg (a.s+b.s)]
  apply lt_of_le_of_lt (abs_sub _ _)
  rw [abs_mul,abs_mul]
  linarith only [sa,sb,abs_nonneg a.s,mul_le_mul_of_nonneg_right ca (abs_nonneg b.s),
    mul_le_mul_of_nonneg_left cb (abs_nonneg a.s)]

theorem seek (h : 0 < sq2 u) (e : sq2 v = sq2 u) :
    ∃ a : Turn, a.act u = v ∧ a.c = (aim u v).1 ∧ a.s = (aim u v).2 := by
  have unit : (dot2 u v/sq2 u)^2+(Plane.det u v/sq2 u)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,lagrange,e,← sq,div_self (by positivity)]
  refine ⟨⟨_,_,unit⟩,?_,rfl,rfl⟩
  apply Prod.ext <;> simp only [Turn.act] <;> field_simp <;> simp only [dot2,Plane.det,sq2] <;> ring

theorem aiming (p : 0 < sq2 u) (h : 0 < δ) {f : V2 → V2}
    (cont : ContinuousAt f v) (e : f v = u) :
    ∀ᶠ z in 𝓝 v, 999/1000 ≤ (aim u (f z)).1 ∧ |(aim u (f z)).2| < δ/3 := by
  have a : ContinuousAt (fun z => (aim u (f z)).1) v := by
    simp only [aim,dot2]; fun_prop
  have b : ContinuousAt (fun z => |(aim u (f z)).2|) v := by
    simp only [aim,Plane.det]; fun_prop
  have i : 999/1000 < (aim u (f v)).1 := by
    rw [e]; change 999/1000 < sq2 u / sq2 u; rw [div_self p.ne']; norm_num
  have j : |(aim u (f v)).2| < δ/3 := by
    rw [e]
    simp only [aim,Plane.det,mul_comm u.2 u.1,sub_self,zero_div,abs_zero]
    positivity
  filter_upwards [a.eventually (lt_mem_nhds i),b.eventually (gt_mem_nhds j)] with z k l
  exact ⟨le_of_lt k,l⟩

end VertexDecision.Retreat
