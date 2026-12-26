import VertexDecision.DyadicEval
import VertexDecision.Spin

noncomputable section
namespace VertexDecision.Universal.Compass
open Flare Tilt VertexDecision.Dyadic SmallRoot
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {n k : ℕ} {a b : Expr}

def digits (n k : ℕ) := budget n (addCost k k) + 2
def probe (n k : ℕ) (a : Expr) (up : Bool) : ℚ :=
  let m := digits n k
  let d := 2 * ((2:ℚ)^m)⁻¹
  a.run n m + if up then d else -d

theorem gap {a b : Expr} (p : a.ready n) (q : b.ready n) (h : a.rank = k)
    (g : b.rank = k) (ne : a.val ≠ b.val) :
    4 * ((2:ℝ)^(digits n k))⁻¹ ≤ |a.val-b.val| := by
  have r := Expr.bound p
  have s := Expr.bound q
  rw [h] at r
  rw [g] at s
  have w := (r.add s.neg).gap (by rw [←sub_eq_add_neg]; exact sub_ne_zero.mpr ne)
  rw [←sub_eq_add_neg] at w
  rw [digits,pow_add,mul_inv_rev]
  norm_num
  linarith only [w]

theorem probe_bounds (p : a.ready n) (k : ℕ) :
    a.val < (probe n k a true:ℝ) ∧ (probe n k a false:ℝ) < a.val ∧
      ∀ b, |(probe n k a b:ℝ) - a.val| < 4 * ((2:ℝ)^(digits n k))⁻¹ := by
  have r := abs_le.mp (Expr.accurate p (digits n k))
  have s : 0 < ((2:ℝ)^(digits n k))⁻¹ := by positivity
  refine ⟨?_,?_,fun b => ?_⟩
  · simp only [probe,ite_true,Rat.cast_add,Rat.cast_mul,Rat.cast_inv,Rat.cast_pow,Rat.cast_ofNat]
    linarith only [r.1,s]
  · simp [probe]
    linarith only [r.2,s]
  cases b <;> simp [probe,abs_lt] <;> constructor <;> linarith only [r.1,r.2,s]

def clear (l : Finset Expr) (t y : ℝ) : Prop :=
  ∀ a ∈ l, a.val ∈ Set.uIcc t y → a.val = t

theorem sample (l : Finset Expr) (p : l.Nonempty) (t : ℝ)
    (cost : ∀ a ∈ l, a.ready n) (level : ∀ a ∈ l, a.rank = k) :
    ∃ a ∈ l, ∃ b, clear l t (probe n k a b) := by
  obtain ⟨a,u,minimal⟩ := Finset.exists_min_image l (fun a => |a.val - t|) p
  obtain ⟨gt,lt,near⟩ := probe_bounds (cost a u) k
  refine ⟨a,u,decide (a.val ≤ t),?_⟩
  intro r v x
  by_contra g
  have e := minimal r v
  have y := Set.mem_uIcc.mp x
  by_cases f : a.val ≤ t
  · simp only [f,decide_true] at y
    rw [abs_of_nonpos (sub_nonpos.mpr f)] at e
    rcases y with y|y
    · have h : a.val < r.val := f.trans_lt (lt_of_le_of_ne y.1 (Ne.symm g))
      have q := gap (cost r v) (cost a u) (level r v) (level a u) h.ne'
      rw [abs_of_pos (sub_pos.mpr h)] at q
      linarith only [q,y.2,(abs_lt.mp (near true)).2]
    rw [abs_of_nonpos (sub_nonpos.mpr y.2)] at e
    linarith only [y.1,e,gt]
  simp only [f,decide_false] at y
  have d := lt_of_not_ge f
  rw [abs_of_pos (sub_pos.mpr d)] at e
  rcases y with y|y
  · rw [abs_of_nonneg (sub_nonneg.mpr y.1)] at e
    linarith only [y.2,e,lt]
  have h : r.val < a.val := y.2.trans_lt d
  have q := gap (cost r v) (cost a u) (level r v) (level a u) h.ne
  rw [abs_of_neg (sub_neg.mpr h)] at q
  linarith only [q,y.1,(abs_lt.mp (near false)).1]

end VertexDecision.Universal.Compass
