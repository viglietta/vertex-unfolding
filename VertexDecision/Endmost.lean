import VertexDecision.TipEdges

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Flare.Sections Plane Separation DiskSection Branches
open scoped Classical

variable {p q : V3} {ε : ℝ}

theorem Nearly.collapse (neg : p.1*q.1 < 0) (v : |p.2.2| < ε*|p.1|) (t : q.2.2 = 0) :
    Nearly ε (squeeze3 0 p) (squeeze3 0 q) := by
  simp only [Nearly,sq3,dot3,squeeze3,t,zero_mul,mul_zero,add_zero]
  have b := pow_lt_pow_left₀ v (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [sq_abs,mul_pow,sq_abs] at b
  have nz : q.1 ≠ 0 := fun e => by rw [e,mul_zero] at neg;exact neg.false
  refine ⟨neg,?_⟩
  linarith only [mul_lt_mul_of_pos_right b (sq_pos_of_ne_zero nz)]

theorem Nearly.level (neg : p.1*q.1 < 0) (v : p.2.2 = 0) (t : q.2.2 = 0) (e : 0 < ε) :
    Nearly ε (squeeze3 0 p) (squeeze3 0 q) := by
  apply collapse neg _ t
  have nz : p.1 ≠ 0 := fun f => by rw [f,zero_mul] at neg;exact neg.false
  rw [v,abs_zero]
  exact mul_pos e (abs_pos.mpr nz)

def Distant (a b c : ℝ) := a ≠ b ∧ |b-c| ≤ |a-c|

theorem Distant.extremal {a b c : ℝ} (e : Distant a b c) :
    (a < b ∧ a < c) ∨ (b < a ∧ c < a) := by
  rcases e with ⟨ne,e⟩
  have h₁ := (le_abs_self (b-c)).trans e
  have h₂ := (neg_le_abs (b-c)).trans e
  rcases lt_or_gt_of_ne ne with p|p
  · refine .inl ⟨p,?_⟩
    by_contra! z
    rw [abs_of_nonneg (sub_nonneg.mpr z)] at h₁
    linarith
  refine .inr ⟨p,?_⟩
  by_contra! z
  rw [abs_of_nonpos (sub_nonpos.mpr z)] at h₂
  linarith

theorem mix_gt {a : ℝ} {b c : V3} (u : a ≤ b.1) (v : a < c.1) (r : Depth) :
    a < (mix b c r.val).1 := by
  simp only [mix,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left u r.rest.le,mul_lt_mul_of_pos_left v r.lo]

theorem mix_lt {a : ℝ} {b c : V3} (u : b.1 ≤ a) (v : c.1 < a) (r : Depth) :
    (mix b c r.val).1 < a := by
  simp only [mix,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left u r.rest.le,mul_lt_mul_of_pos_left v r.lo]

theorem mix_slide {a b : V3} (u : a.1 < b.1) (r : Depth) :
    a.1 < (mix a b r.val).1 ∧ (mix a b r.val).1 < b.1 := by
  refine ⟨mix_gt le_rfl u r,?_⟩
  simp only [mix,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
  linarith only [mul_lt_mul_of_pos_left u r.rest]

theorem mix_down {a b : V3} (u : b.1 < a.1) (r : Depth) :
    b.1 < (mix a b r.val).1 ∧ (mix a b r.val).1 < a.1 := by
  refine ⟨?_,mix_lt le_rfl u r⟩
  simp only [mix,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
  linarith only [mul_lt_mul_of_pos_left u r.rest]

def Endmost (g : Blueprint) :=
  (g.A.1 < g.B.1 ∧ g.A.1 < g.C.1 ∧ g.A.1 < g.D.1) ∨
  (g.B.1 < g.A.1 ∧ g.C.1 < g.A.1 ∧ g.D.1 < g.A.1)

theorem Pattern.endmost (p : Pattern) {a b c : V3} (z : ℝ) (m : Bool)
    (e : Distant a.1 b.1 c.1) : Endmost (p.build a b c z m) := by
  rcases e.extremal with ⟨u,v⟩|⟨u,v⟩
  · exact .inl ⟨u,v,mix_gt (mix_slide u p.side).1.le v p.toward⟩
  exact .inr ⟨u,v,mix_lt (mix_down u p.side).2.le v p.toward⟩

namespace Blueprint
variable (g : Blueprint)

theorem ends (a : Endmost g) (z : (g.X 0).1 ≠ (g.Z 0).1) :
    ((g.A.1-g.C.1)*((g.Z 0).1-(g.X 0).1) < 0 ∨
      (g.U.1-g.A.1)*((g.Z 0).1-(g.X 0).1) < 0) ∧
    (g.B.1-g.A.1)*(g.A.1-g.U.1) < 0 := by
  rcases a with ⟨u,v,w⟩|⟨u,v,w⟩
  · have k : g.A.1 < g.U.1 := (mix_down w g.cuts.u).1
    refine ⟨?_,mul_neg_of_pos_of_neg (sub_pos.mpr u) (sub_neg.mpr k)⟩
    rcases lt_or_gt_of_ne z with h|h
    · exact .inl (mul_neg_of_neg_of_pos (sub_neg.mpr v) (sub_pos.mpr h))
    exact .inr (mul_neg_of_pos_of_neg (sub_pos.mpr k) (sub_neg.mpr h))
  have k : g.U.1 < g.A.1 := (mix_slide w g.cuts.u).2
  refine ⟨?_,mul_neg_of_neg_of_pos (sub_neg.mpr u) (sub_pos.mpr k)⟩
  rcases lt_or_gt_of_ne z with h|h
  · exact .inr (mul_neg_of_neg_of_pos (sub_neg.mpr k) (sub_pos.mpr h))
  exact .inl (mul_neg_of_pos_of_neg (sub_pos.mpr v) (sub_neg.mpr h))

theorem middle_signs (e : g.U.1 ≠ g.V.1) :
    (g.V.1-g.U.1)*((g.Y 0).1-g.V.1) < 0 ∨
      (g.U.1-(g.X 0).1)*(g.V.1-g.U.1) < 0 := by
  rcases lt_or_gt_of_ne e with h|h
  · rcases lt_or_ge (g.W 0).1 g.V.1 with k|k
    · exact .inl (mul_neg_of_pos_of_neg (sub_pos.mpr h) (sub_neg.mpr (mix_slide k g.cuts.y).2))
    exact .inr (mul_neg_of_neg_of_pos (sub_neg.mpr (mix_down (h.trans_le k) g.cuts.x).1)
      (sub_pos.mpr h))
  rcases lt_or_ge g.V.1 (g.W 0).1 with k|k
  · exact .inl (mul_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr (mix_down k g.cuts.y).1))
  exact .inr (mul_neg_of_pos_of_neg (sub_pos.mpr (mix_slide (k.trans_lt h) g.cuts.x).2)
    (sub_neg.mpr h))

theorem last_signs (x : (g.X 0).1 ≠ (g.Y 0).1) (z : (g.X 0).1 ≠ (g.Z 0).1)
    (y : (g.Y 0).1 ≠ (g.Z 0).1) :
    ((g.X 0).1-(g.Z 0).1)*((g.Z 0).1-(g.Y 0).1) < 0 ∨
      ((g.Z 0).1-(g.Y 0).1)*((g.Y 0).1-(g.X 0).1) < 0 := by
  rcases lt_or_gt_of_ne y with h|h
  · rcases lt_or_gt_of_ne z with k|k
    · exact .inl (mul_neg_of_neg_of_pos (sub_neg.mpr k) (sub_pos.mpr h))
    exact .inr (mul_neg_of_pos_of_neg (sub_pos.mpr h) (sub_neg.mpr (h.trans k)))
  rcases lt_or_gt_of_ne z with k|k
  · exact .inr (mul_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr (k.trans h)))
  exact .inl (mul_neg_of_pos_of_neg (sub_pos.mpr k) (sub_neg.mpr h))

end Blueprint

end VertexDecision.Cap.Patch
