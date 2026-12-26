import VertexDecision.TenEndData

noncomputable section
namespace VertexDecision.Ten.End
open Flare

variable {d δ x y z : ℝ}

theorem triangle_base (a : Range d δ) : Base (H d δ) triangle := by
  refine ⟨a.bend_pos,a.unit,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [triangle,Tight,Fin.reduceFinMk]
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [triangle,Plane.det,Fin.reduceFinMk,Fin.reduceAdd] <;>
    linarith only [a.bend_hi]

set_option maxHeartbeats 1500000 in
theorem flat_base (a : Range d δ)
    (l : 277/100 ≤ y) (m : y ≤ 298/100) (r : 277/100 ≤ z) (s : z ≤ 298/100) :
    Base (H d δ) (flat d y z) := by
  refine ⟨a.bend_pos,a.unit,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [flat,Tight,Fin.reduceFinMk,abs_le,abs_of_pos a.pos] <;>
      repeat' first | apply And.intro | linarith only [l,m,r,s,a.pos,a.small]
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [flat,Plane.det,Fin.reduceFinMk,Fin.reduceAdd] <;>
    linarith only [a.bend_d,a.pos,a.small,l,m,r,s]

set_option maxHeartbeats 1500000 in
theorem tether_base (a : Range d δ) : Base (H d δ) (tether d δ) := by
  refine ⟨a.bend_pos,a.unit,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [tether,front,Tight,Fin.reduceFinMk,abs_le,abs_of_pos a.pos] <;>
      repeat' first | apply And.intro | linarith only [a.low,a.top,a.pos,a.small]
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [tether,front,Plane.det,Fin.reduceFinMk,Fin.reduceAdd] <;>
    linarith only [a.bend_d,a.bend_δ,a.pos,a.small,a.low,a.top]

set_option maxHeartbeats 2000000 in
theorem jawR_base (a : Range d δ)
    (l : 1/2 ≤ x) (m : x ≤ 1) (r : 15/8 ≤ y) (s : y ≤ 23/8) :
    Base (H d δ) (jawR d x y) := by
  refine ⟨a.bend_pos,a.unit,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [jawR,front,Tight,Fin.reduceFinMk,abs_le,abs_of_pos a.pos] <;>
      repeat' first | apply And.intro | linarith only [l,m,r,s,a.pos,a.small]
  have g := mul_le_mul_of_nonneg_left l a.pos.le
  have h := mul_le_mul_of_nonneg_left m a.pos.le
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [jawR,front,Plane.det,Fin.reduceFinMk,Fin.reduceAdd] <;>
    linarith only [a.bend_d,a.pos,a.small,l,m,r,s,g,h]

set_option maxHeartbeats 2000000 in
theorem jawL_base (a : Range d δ)
    (l : 1/2 ≤ x) (m : x ≤ 1) (r : 15/8 ≤ y) (s : y ≤ 23/8) :
    Base (H d δ) (jawL d x y) := by
  refine ⟨a.bend_pos,a.unit,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [jawL,front,Tight,Fin.reduceFinMk,abs_le,abs_of_pos a.pos] <;>
      repeat' first | apply And.intro | linarith only [l,m,r,s,a.pos,a.small]
  have g := mul_le_mul_of_nonneg_left l a.pos.le
  have h := mul_le_mul_of_nonneg_left m a.pos.le
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [jawL,front,Plane.det,Fin.reduceFinMk,Fin.reduceAdd] <;>
    linarith only [a.bend_d,a.pos,a.small,l,m,r,s,g,h]

def upperR (d : ℝ) := jawR d (1/2) (15/8)
def upperL (d : ℝ) := jawL d (1/2) (15/8)
def fixedR (d : ℝ) := jawR d 1 (23/8-1/10000000000)
def fixedL (d : ℝ) := jawL d 1 (23/8-1/10000000000)

def shape {m n : ℕ} [NeZero n] (d δ : ℝ) (f : Fin n → V2) (c : Fin m → Index n) :=
  expand f (H d δ) (τ δ) c

theorem comparison_strict (a : Range d δ)
    (l : 277/100 ≤ y) (m : y ≤ 298/100) (r : 277/100 ≤ z) (s : z ≤ 298/100) :
    Strict (shape d δ (flat d y z) comparison) :=
  (flat_base a l m r s).strict a.positive a.frac_bound comparison_laws (by decide)

theorem pointed_strict (a : Range d δ) :
    Strict (shape d δ (tether d δ) pointed) ∧
    Strict (shape d δ (upperR d) pointed) ∧
    Strict (shape d δ (upperL d) pointed) ∧
    Strict (shape d δ (fixedR d) lowerR) ∧
    Strict (shape d δ (fixedL d) lowerL) ∧
    Strict (shape d δ triangle pendant) := by
  refine ⟨(tether_base a).strict a.positive a.frac_bound pointed_laws (by decide),
    (jawR_base a ?_ ?_ ?_ ?_).strict a.positive a.frac_bound pointed_laws (by decide),
    (jawL_base a ?_ ?_ ?_ ?_).strict a.positive a.frac_bound pointed_laws (by decide),
    (jawR_base a ?_ ?_ ?_ ?_).strict a.positive a.frac_bound lowerR_laws (by decide),
    (jawL_base a ?_ ?_ ?_ ?_).strict a.positive a.frac_bound lowerL_laws (by decide),
    (triangle_base a).strict a.positive a.frac_bound pendant_laws (by decide)⟩ <;> norm_num

end VertexDecision.Ten.End
