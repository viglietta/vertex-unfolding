import VertexDecision.NarrowTriangle

noncomputable section
namespace VertexDecision.Narrow
open Flare Branches
open WeakPrecision (cos_le)

def corner (D t h : ℝ) (a : Turn) : V2 :=
  ((-D, (D+2)*t+h-1203/500) : V2) + a.act (-2,1203/500)

def gap (t : ℝ) (a : Turn) : ℝ :=
  (1203/500-2*t)*(a.c-1) - (2+1203/500*t)*a.s

def weight (D t h : ℝ) (a : Turn) : ℝ :=
  -(corner D t h a).1 + t*(corner D t h a).2

def level (D t h off : ℝ) (a : Turn) (c s : ℝ) : ℝ :=
  let z := corner D t h a
  (z.2+t*z.1)*c + (-z.1+t*z.2)*s - off

theorem level_eq (D t h off : ℝ) (a : Turn) (c s : ℝ) :
    level D t h off a c s = (gap t a+h)*c + weight D t h a*s - off := by
  simp only [level,weight,corner,gap,Turn.act,Prod.fst_add,Prod.snd_add]
  ring

theorem gap_bounds {t : ℝ} {a : Turn} (ha : Small a)
    (lt : 0 ≤ t) (ut : t ≤ 1/100) :
    -(5*a.s) ≤ gap t a ∧ gap t a ≤ -2*a.s := by
  have loss' : 1-a.c ≤ a.s := by
    nlinarith only [(loss ha).2,ha.2.1,mul_le_mul_of_nonneg_right ha.2.2 ha.2.1]
  have p := mul_le_mul_of_nonneg_left (cos_le a) lt
  have q := mul_le_mul_of_nonneg_right ut (sub_nonneg.mpr (cos_le a))
  have r := mul_le_mul_of_nonneg_right ut ha.2.1
  unfold gap
  constructor <;> linarith only [loss',ha.2.1,cos_le a,p,q,r,mul_nonneg lt ha.2.1]

theorem weight_bounds {D t h : ℝ} {a : Turn} (ha : Small a)
    (lt : 0 ≤ t) (ut : t ≤ 1/100) (lo : 1/2 ≤ D*t+h) (hi : D*t+h ≤ 2) :
    D ≤ weight D t h a ∧ weight D t h a ≤ D+3 := by
  have y : 0 ≤ (corner D t h a).2 ∧ (corner D t h a).2 ≤ 3 := by
    simp only [corner,Turn.act,Prod.snd_add]
    constructor <;> linarith only [ha.1,ha.2.1,ha.2.2,cos_le a,lo,hi,lt,ut]
  have q := mul_nonneg lt y.1
  have r := mul_le_mul ut y.2 y.1 (by norm_num)
  unfold weight
  simp only [corner,Turn.act,Prod.fst_add] at q r ⊢
  constructor <;> linarith only [ha.1,ha.2.1,ha.2.2,cos_le a,q,r]

theorem direct {D t h : ℝ} {a : Turn} (ha : Small a)
    (lt : 0 ≤ t) (ut : t ≤ 1/100) (lo : 1/2 ≤ D*t+h) (hi : D*t+h ≤ 2)
    (off : h ≤ 0) {c s : ℝ} (bc : 0 ≤ c) (bc' : c ≤ 1) (bs : 0 ≤ s)
    (test : level D t h h a c s ≤ 0) : D*s ≤ 5*a.s := by
  rw [level_eq] at test
  have p := mul_le_mul_of_nonneg_right (gap_bounds ha lt ut).1 bc
  have q := mul_le_mul_of_nonneg_right bc' ha.2.1
  have r := mul_le_mul_of_nonpos_right bc' off
  have w := mul_le_mul_of_nonneg_right (weight_bounds ha lt ut lo hi).1 bs
  linarith only [test,p,q,r,w]

theorem final_sine {a : ℕ → Turn} {n : ℕ} (ha : Row a (n+1)) :
    (a (n+1)).s ≤ 7/1000 := by
  have z := ha.1 n (by omega)
  have l := step z (ha.1 (n+1) le_rfl) (ha.2 n (by omega))
  nlinarith only [z.2.1,z.2.2,l]

theorem reflection_impossible {L t h : ℝ} {a b : ℕ → Turn} {n m : ℕ}
    (left : Row a (m+1)) (right : Row b (n+1)) (big : 10 ≤ L)
    (lt : 0 ≤ t) (ut : t ≤ 1/100) (line : L*t = 11/20)
    (rise : 3/20 ≤ h) (top : h ≤ 1/5)
    {c s : ℝ} (bc : 99/100 ≤ c) (bu : c ≤ 1)
    (l : level (2*L) t h 0 (a (m+1)) c s ≤ 0)
    (r : level L t 0 0 (b (n+1)) c (-s) ≤ 0) : False := by
  have last := left.1 (m+1) le_rfl
  have g : 11/100 ≤ gap t (a (m+1)) + h := by
    linarith only [(gap_bounds last lt ut).1,final_sine left,rise]
  have x := mul_le_mul g bc (by norm_num) (by linarith only [g])
  have w := weight_bounds (D:=2*L) (h:=h) last lt ut
    (by linarith only [line,rise]) (by linarith only [line,top])
  rw [level_eq] at l
  rcases le_total 0 s with pos|neg
  · linarith only [l,x,mul_nonneg (show 0 ≤ weight (2*L) t h (a (m+1)) by
      linarith only [w.1,big]) pos]
  have e := direct (D:=L) (h:=0) (right.1 (n+1) le_rfl) lt ut
    (by linarith only [line]) (by linarith only [line]) le_rfl
    (by linarith only [bc]) bu (neg_nonneg.mpr neg) r
  have low := mul_le_mul_of_nonpos_right (show weight (2*L) t h (a (m+1)) ≤ 3*L by
    linarith only [w.2,big]) neg
  linarith only [x,l,e,final_sine right,low]

theorem joint_entry {a : ℕ → Turn} {n : ℕ} (ha : ∀ i, i ≤ n → Small (a i))
    (sep : ∀ i, i < n → Separated (tip (a i) (a (i+1))))
    {D t h : ℝ} (big : 10 ≤ D) (lt : 0 ≤ t) (ut : t ≤ 1/100)
    (lo : 1/2 ≤ D*t+h) (hi : D*t+h ≤ 2) (off : h ≤ 0)
    {b : Turn} (bc : 0 ≤ b.c) (bs : 0 ≤ b.s) (test : level D t h h (a n) b.c b.s ≤ 0)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    9 * |(b.c-1)*x + b.s*y| < (1/2 : ℝ) ^ (2 ^ (n+1) : ℕ) := by
  have aux := direct (ha n le_rfl) lt ut lo hi off bc (cos_le b) bs test
  have s : 2*b.s ≤ (a n).s := by
    linarith only [aux,mul_le_mul_of_nonneg_right big bs]
  have dc : 1-b.c ≤ b.s := by
    nlinarith only [b.unit,bc,bs,mul_nonneg bc bs]
  have dx : |(b.c-1)*x| ≤ b.s := by
    rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr (cos_le b))]
    nlinarith only [dc,mul_le_mul_of_nonneg_left hx
      (neg_nonneg.mpr (sub_nonpos.mpr (cos_le b)))]
  have dy : |b.s*y| ≤ b.s := by
    rw [abs_mul,abs_of_nonneg bs]
    simpa using mul_le_mul_of_nonneg_left hy bs
  linarith only [abs_add_le ((b.c-1)*x) (b.s*y),dx,dy,s,row_bound (geometric_row ha sep)]

end VertexDecision.Narrow
