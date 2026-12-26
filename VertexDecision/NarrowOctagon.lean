import VertexDecision.NarrowJoint
import VertexDecision.Strip

noncomputable section
namespace VertexDecision.Narrow
open Flare

def model : Fin 8 → ℤ × ℤ
  | 0 => (-24951,-625)
  | 1 => (0,0)
  | 2 => (7500,150)
  | 3 => (75000,150)
  | 4 => (85000,150)
  | 5 => (125000,-1850)
  | 6 => (25000,-60000)
  | 7 => (-26926,-50000)

def changeY (i : Fin 8) : ℤ := if i = 4 then -10000 else 0

def vertex (r : ℝ) (i : Fin 8) : V2 :=
  ((model i).1/25000, ((model i).2+r*changeY i)/25000)

def area (i j : Fin 8) : ℤ :=
  ((model (i+1)).1 - (model i).1) * ((model j).2 - (model i).2) -
  ((model (i+1)).2 - (model i).2) * ((model j).1 - (model i).1)

def delta (i j : Fin 8) : ℤ :=
  ((model (i+1)).1 - (model i).1) * (changeY j - changeY i) -
  (changeY (i+1) - changeY i) * ((model j).1 - (model i).1)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
theorem clockwise {r : ℝ} (pos : 0 < r) (hi : r ≤ 1/50)
    (i j : Fin 8) (a : i ≠ j) (b : i+1 ≠ j) :
    Plane.det (vertex r (i+1) - vertex r i) (vertex r j - vertex r i) < 0 := by
  have table : ∀ k l, k ≠ l → k+1 ≠ l →
      area k l ≤ 0 ∧ 50*area k l + delta k l < 0 := by decide
  have lo : (area i j:ℝ) ≤ 0 := by exact_mod_cast (table i j a b).1
  have up : 50*(area i j:ℝ)+delta i j < 0 := by exact_mod_cast (table i j a b).2
  have e : (area i j:ℝ)+r*delta i j < 0 := by
    linarith only [mul_neg_of_pos_of_neg pos up,
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1-50*r by linarith only [hi]) lo]
  unfold area delta at e
  push_cast at e
  simp only [vertex,Plane.det,Prod.fst_sub,Prod.snd_sub]
  linarith only [e]

def proj (r k : ℝ) (i : Fin 8) : ℝ := (vertex r i).2 + k * (vertex r i).1

set_option maxHeartbeats 1000000 in
theorem distances {r k : ℝ} (hi : r ≤ 1/50) (pos : 0 < k) (lt : k < r)
    (sm : k < 11/1000) (i : Fin 8) :
    (i ≠ 3 → proj r k i < proj r k 3) ∧
    |proj r k i - proj r k (i+1)| < 237/100 := by
  have h : 0 < r := pos.trans lt
  fin_cases i <;> norm_num [proj,vertex,model,changeY,abs_lt,Fin.reduceFinMk,
    Fin.reduceAdd] <;> constructor <;> repeat' first | constructor | linarith

def axis (r : ℝ) : V2 :=
  (-8*r/(16+r^2), (r^2-16)/(16+r^2))

theorem axis_length (r : ℝ) : sq2 (axis r) = 1 := by
  simp only [axis,sq2,dot2]
  field_simp
  ring

theorem projection {r : ℝ} (pos : 0 < r) (hi : r ≤ 1/50) (i : Fin 8) :
    (i ≠ 3 → dot2 (axis r) (vertex r 3) < dot2 (axis r) (vertex r i)) ∧
    |dot2 (axis r) (vertex r i) - dot2 (axis r) (vertex r (i+1))| < 237/100 := by
  have den : 0 < 16-r^2 := by nlinarith
  let k := 8*r/(16-r^2)
  have kp : 0 < k := by unfold k; positivity
  have kl : k < r := by
    unfold k
    rw [div_lt_iff₀ den]
    exact mul_comm (8:ℝ) r ▸ mul_lt_mul_of_pos_left (by nlinarith : 8 < 16-r^2) pos
  have ks : k < 11/1000 := by
    unfold k
    rw [div_lt_iff₀ den]
    nlinarith
  let f := (16-r^2)/(16+r^2)
  have fp : 0 < f := by unfold f; positivity
  have fl : f ≤ 1 := by
    unfold f
    rw [div_le_one (by positivity)]
    nlinarith
  have factor (j : Fin 8) : dot2 (axis r) (vertex r j) = -(f * proj r k j) := by
    simp only [dot2,axis,f,k,proj]
    field_simp
    ring
  obtain ⟨it,sp⟩ := distances hi kp kl ks i
  rw [factor,factor,factor]
  constructor
  · exact fun ne => neg_lt_neg (mul_lt_mul_of_pos_left (it ne) fp)
  rw [neg_sub_neg,← mul_sub,abs_mul,abs_of_pos fp,abs_sub_comm]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) fl) sp

private theorem upper_half {r : ℝ} {x y : ℝ} (unit : x*x+y*y=1) (hy : 0 ≤ y)
    (bound : ∀ i j, dot2 (x,y) (vertex r i - vertex r j) ≤ 237/100) : False := by
  have l := bound 0 5
  have u := bound 5 0
  have a := bound 3 6
  have s := bound 2 6
  have t := bound 0 6
  norm_num [dot2,vertex,model,changeY] at l u a s t
  have z : y ≤ 1 := by nlinarith only [unit,sq_nonneg x,sq_nonneg (y-1)]
  have low : -41/100 ≤ x := by linarith only [l,hy]
  have high : x ≤ 41/100 := by linarith only [u,z]
  have k : 1-x*x ≤ y := by nlinarith only [unit,mul_le_mul_of_nonneg_right z hy]
  rcases le_total 0 x with pos|neg
  · linarith only [s,a,k,mul_le_mul_of_nonneg_right high pos]
  · linarith only [s,t,k,mul_le_mul_of_nonpos_right low neg]

theorem wide {r : ℝ} {S : Set V2} (keep : ∀ i, vertex r i ∈ S) : ExceedsWidth S (237/100) := by
  intro v h
  by_contra! bad
  rcases le_total 0 v.2 with pos|neg
  · exact upper_half (r:=r) h pos (fun i j => bad _ (keep i) _ (keep j))
  · refine upper_half (r:=r) (x:=-v.1) (y:=-v.2) ?_ (neg_nonneg.mpr neg) ?_
    · simpa only [sq2,dot2,neg_mul_neg] using h
    intro i j
    have r := bad _ (keep j) _ (keep i)
    simp only [dot2,Prod.fst_sub,Prod.snd_sub] at r ⊢
    linarith only [r]

end VertexDecision.Narrow
