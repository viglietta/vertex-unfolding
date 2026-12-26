import VertexDecision.Array
import VertexDecision.Quadratic

noncomputable section
namespace VertexDecision.Restrict
open VertexDecision.Array

variable {W : Type}

def Good (x : ℝ) := 1/2 ≤ x ∧ x ≤ 2
def Center (x : ℝ) := 3/4+x
def Small (x : ℝ) := |x| ≤ 1/4
def Runs (X : W → ℝ) (G : List (Equation W)) := ∀ g ∈ G, g.holds X

@[simp] theorem empty (X : W → ℝ) : Runs X [] := by simp [Runs]

@[simp] theorem cons (X : W → ℝ) (g : Equation W) (G : List (Equation W)) :
    Runs X (g :: G) ↔ g.holds X ∧ Runs X G := by simp [Runs]

@[simp] theorem append (X : W → ℝ) (G H : List (Equation W)) :
    Runs X (G ++ H) ↔ Runs X G ∧ Runs X H := by
  simp only [Runs,List.mem_append,or_imp,forall_and]

variable {x y : ℝ}

theorem Small.good (h : Small x) : Good (Center x) := by
  obtain ⟨l,r⟩ := abs_le.mp h
  unfold Good Center
  constructor <;> linarith

theorem Small.neg (h : Small x) : Small (-x) := by simpa [Small] using h

theorem Small.total (g : Small x) (h : Small y) : Good (Center x+Center y) := by
  obtain ⟨a,b⟩ := abs_le.mp g
  obtain ⟨c,d⟩ := abs_le.mp h
  unfold Good Center
  constructor <;> linarith

theorem Small.sq (g : Small x) : Small (x^2) := by
  have hx := sq_le_sq' (abs_le.mp g).1 (abs_le.mp g).2
  unfold Small
  rw [abs_of_nonneg (sq_nonneg _)]
  linarith

theorem good_recip {a b : ℝ} (g : Good a) (h : a*b = 1) : Good b := by
  obtain ⟨l,r⟩ := g
  have pos : 0 < b := pos_of_mul_pos_right (by linarith : 0 < a*b) (by linarith)
  exact ⟨by nlinarith,by nlinarith⟩

abbrev SqAux := Fin 11

def square (c k x y : W) (u : SqAux → W) : List (Equation W) :=
  [.add x (u 0) k,.add x c (u 1),.add (u 0) c (u 2),
   .inv (u 1) (u 3),.inv (u 2) (u 4),.add (u 3) (u 4) (u 5),.inv (u 5) (u 6),
   .add (u 6) (u 7) k,.add (u 7) c (u 8),.add (u 6) (u 9) (u 8),
   .add (u 9) c (u 10),.add (u 6) y (u 10)]

def sqValues (x : ℝ) : SqAux → ℝ :=
  let a := 3/2+x
  let b := 3/2-x
  let d := x^2/3
  fun n => match n.val with
    | 0 => Center (-x)
    | 1 => a
    | 2 => b
    | 3 => a⁻¹
    | 4 => b⁻¹
    | 5 => a⁻¹+b⁻¹
    | 6 => 3/4-d
    | 7 => Center d
    | 8 => 3/2+d
    | 9 => Center (2*d)
    | _ => 3/2+2*d

private theorem inv_sum (g : Small x) :
    ((3/2+x)⁻¹ + (3/2-x)⁻¹)*(3/4-x^2/3) = 1 := by
  obtain ⟨l,r⟩ := abs_le.mp g
  have p : 0 < 3/2+x := by linarith
  have q : 0 < 3/2-x := by linarith
  rw [show 3/4-x^2/3 = (3/2+x)*(3/2-x)/3 by ring]
  linear_combination (3/2-x)/3 * inv_mul_cancel₀ p.ne' + (3/2+x)/3 * inv_mul_cancel₀ q.ne'

theorem sqValues_good (g : Small x) (i : SqAux) : Good (sqValues x i) := by
  obtain ⟨l,r⟩ := abs_le.mp g
  have p : Good (3/2+x) := ⟨by linarith,by linarith⟩
  have q : Good (3/2-x) := ⟨by linarith,by linarith⟩
  have a := good_recip p (mul_inv_cancel₀ (by linarith : 3/2+x ≠ 0))
  have b := good_recip q (mul_inv_cancel₀ (by linarith : 3/2-x ≠ 0))
  have s := sq_le_sq' l r
  have n := sq_nonneg x
  have j : Good (3/4-x^2/3) := ⟨by linarith,by linarith⟩
  have k := good_recip j ((mul_comm _ _).trans (inv_sum g))
  fin_cases i
  · exact g.neg.good
  · exact p
  · exact q
  · exact a
  · exact b
  · exact k
  · exact j
  · change Good (Center (x^2/3))
    unfold Good Center; constructor <;> linarith
  · change Good (3/2+x^2/3)
    unfold Good; constructor <;> linarith
  · change Good (Center (2*(x^2/3)))
    unfold Good Center; constructor <;> linarith
  · change Good (3/2+2*(x^2/3))
    unfold Good; constructor <;> linarith

variable {X : W → ℝ} {c k i j : W} {u : SqAux → W}

theorem run_square (g : Small x) (hc : X c = 3/4) (hk : X k = 3/2)
    (hi : X i = Center x) (hj : X j = Center (x^2)) (hu : ∀ n, X (u n) = sqValues x n) :
    Runs X (square c k i j u) := by
  obtain ⟨l,r⟩ := abs_le.mp g
  have p : 0 < 3/2+x := by linarith
  have q : 0 < 3/2-x := by linarith
  simp only [square,cons,empty,and_true,Equation.holds,hc,hk,hi,hj,hu]
  simp [sqValues,Center,mul_inv_cancel₀ p.ne',mul_inv_cancel₀ q.ne',inv_sum g]
  repeat' apply And.intro
  all_goals ring

theorem square_sound (hc : X c = 3/4) (hk : X k = 3/2)
    (h : Runs X (square c k i j u)) : X j = Center ((X i-3/4)^2) := by
  simp only [square,cons,empty,and_true,Equation.holds,hc,hk] at h
  obtain ⟨e,a,b,p,q,m,n,r,s,t,v,w⟩ := h
  have cross : X (u 1) * X (u 2) * X (u 5) = 3 := by
    linear_combination X (u 2) * p + X (u 1) * q - X (u 1) * X (u 2) * m + e - a - b
  have inv : X (u 1) * X (u 2) = 3*X (u 6) := by
    linear_combination X (u 6) * cross - X (u 1) * X (u 2) * n
  rw [←a,←b,show X (u 0) = 3/2-X i by linarith] at inv
  unfold Center
  linarith

end VertexDecision.Restrict
