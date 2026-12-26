import VertexDecision.Branches

noncomputable section
namespace VertexDecision.WeakPrecision
open Branches

def Small (a : Turn) : Prop := 99 / 100 ≤ a.c ∧ 0 ≤ a.s ∧ a.s ≤ 1 / 100

def tipX (a b : Turn) (h : ℝ) : ℝ :=
  (-3 + 2 * a.c) * b.c + (h + 2 * a.s) * b.s

def row (a : ℕ → Turn) (h : ℕ → ℝ) (n : ℕ) : Prop :=
  (∀ i, i ≤ n → Small (a i)) ∧
  ∀ i, i < n → 999 / 1000 ≤ h i ∧ tipX (a i) (a (i+1)) (h i) ≤ -1

theorem cos_le (a : Turn) : a.c ≤ 1 := by
  nlinarith [a.unit, sq_nonneg a.s, sq_nonneg (a.c - 1)]

theorem step {a b : Turn} {h : ℝ} (ha : Small a) (hb : Small b)
    (low : 999 / 1000 ≤ h) (test : tipX a b h ≤ -1) : b.s ≤ 2*a.s^2 := by
  have u : 2*(1-a.c) ≤ 3/2*a.s^2 := by
    nlinarith only [a.unit, mul_nonneg (sub_nonneg.mpr (cos_le a))
      (show 0 ≤ a.c - 1/3 by linarith only [ha.1])]
  have v := mul_le_mul_of_nonneg_left (cos_le b) (sub_nonneg.mpr (cos_le a))
  have w := mul_le_mul_of_nonneg_right
    (show 3/4 ≤ h + 2*a.s by linarith only [low,ha.2.1]) hb.2.1
  unfold tipX at test
  linarith only [test, v, w, u, cos_le b]

theorem row_bound {a : ℕ → Turn} {h : ℕ → ℝ} {n : ℕ} (r : row a h n) :
    2 * (a n).s < (1/2 : ℝ) ^ (2 ^ (n+1) : ℕ) := by
  induction n with
  | zero =>
    norm_num
    linarith only [(r.1 0 le_rfl).2.2]
  | succ i ih =>
    have sub : row a h i :=
      ⟨fun k hk => r.1 k (by omega), fun k hk => r.2 k (by omega)⟩
    have l := r.2 i (by omega)
    have s := step (sub.1 i le_rfl) (r.1 (i+1) le_rfl) l.1 l.2
    have b := ih sub
    have nn : 0 ≤ 2*(a i).s := by linarith only [(sub.1 i le_rfl).2.1]
    rw [pow_succ 2 (i+1),pow_mul]
    nlinarith only [s, pow_lt_pow_left₀ b nn (show (2:ℕ) ≠ 0 by decide)]

def tipLeft (L : ℝ) (a : Turn) : ℝ := -L - (5/3)*(a.c + a.s)
def tipHigh (a : Turn) : ℝ := -1 + (5/3)*(a.c - a.s)

def score (L t : ℝ) (a b : Turn) : ℝ :=
  (tipHigh a + t * tipLeft L a) * b.c + (-tipLeft L a + t * tipHigh a) * b.s

theorem sine_bound {L t : ℝ} {a b : Turn} (big : 10 ≤ L)
    (slope : t * (3*L + 5) = 2) (ha : Small a) (bc : 0 ≤ b.c)
    (bs : 0 ≤ b.s) (test : score L t a b ≤ 0) : b.s ≤ a.s := by
  have pos : 0 < t := by
    by_contra! e
    linarith only [slope, mul_nonpos_of_nonpos_of_nonneg e
      (show 0 ≤ 3*L + 5 by linarith only [big])]
  have lt : t ≤ 1 := by nlinarith only [big,slope,pos]
  have ca : 1-a.c ≤ a.s := by
    nlinarith only [a.unit,ha.2.1,ha.2.2,
      mul_nonneg (show 0 ≤ a.c by linarith only [ha.1]) (sub_nonneg.mpr (cos_le a))]
  have hi : 0 ≤ tipHigh a := by
    unfold tipHigh
    linarith only [ha.1,ha.2.2]
  have weight : L ≤ -tipLeft L a + t * tipHigh a := by
    unfold tipLeft
    linarith only [ha.1,ha.2.1,mul_nonneg pos.le hi]
  have lower : -(5*a.s) ≤ tipHigh a + t * tipLeft L a := by
    unfold tipHigh tipLeft
    nlinarith only [slope, ca, mul_nonneg pos.le (sub_nonneg.mpr (cos_le a)),
      mul_le_mul_of_nonneg_right lt ha.2.1]
  have p := mul_le_mul_of_nonneg_right lower bc
  have q := mul_le_mul_of_nonneg_right (cos_le b) ha.2.1
  unfold score at test
  linarith only [p,q,test,bs,mul_le_mul_of_nonneg_right weight bs,
    mul_le_mul_of_nonneg_right big bs]

theorem joint_entry {a : ℕ → Turn} {h : ℕ → ℝ} {n : ℕ} (r : row a h n)
    {L t : ℝ} (big : 10 ≤ L) (slope : t * (3*L + 5) = 2)
    {b : Turn} (bc : 0 ≤ b.c) (bs : 0 ≤ b.s) (test : score L t (a n) b ≤ 0)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |(b.c-1)*x + b.s*y| < (1/2 : ℝ) ^ (2 ^ (n+1) : ℕ) := by
  have s := sine_bound big slope (r.1 n le_rfl) bc bs test
  have d : 1-b.c ≤ b.s := by
    nlinarith only [b.unit,bc,bs,mul_nonneg bc bs]
  have dx : |(b.c-1)*x| ≤ b.s := by
    rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr (cos_le b))]
    nlinarith only [d,mul_le_mul_of_nonneg_left hx (neg_nonneg.mpr (sub_nonpos.mpr (cos_le b)))]
  have dy : |b.s*y| ≤ b.s := by
    rw [abs_mul,abs_of_nonneg bs]
    simpa using mul_le_mul_of_nonneg_left hy bs
  apply lt_of_le_of_lt (abs_add_le _ _)
  linarith only [dx,dy,s,row_bound r]

end VertexDecision.WeakPrecision
