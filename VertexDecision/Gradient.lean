import VertexDecision.Energy
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

noncomputable section
namespace VertexDecision.RealSystem

variable {V : Type}

def word (x : V → ℝ) (l : List V) : ℝ := (l.map x).prod

def rc : Gate V → Fin 3 → ℤ
  | .one _ => ![1,-1,0]
  | .add _ _ _ => ![1,1,-1]
  | .mul _ _ _ => ![1,-1,0]

def rl : Gate V → Fin 3 → List V
  | .one a => ![[a],[],[]]
  | .add a b c => ![[a],[b],[c]]
  | .mul a b c => ![[a,b],[c],[]]

def dl : Gate V → Fin 3 → List V
  | .mul a b _ => ![[b],[a],[]]
  | _ => ![[],[],[]]

variable [DecidableEq V]

def dc (i : V) : Gate V → Fin 3 → ℤ
  | .one a => ![if a=i then 1 else 0,0,0]
  | .add a b c | .mul a b c =>
      ![if a=i then 1 else 0, if b=i then 1 else 0, if c=i then -1 else 0]

omit [DecidableEq V] in
theorem residual_eq (x : V → ℝ) (g : Gate V) :
    residual g x = ∑ j : Fin 3, (rc g j : ℝ)*word x (rl g j) := by
  cases g <;> simp [residual,word,rc,rl,Fin.sum_univ_succ] <;> ring

theorem partial_eq (x : V → ℝ) (g : Gate V) (i : V) :
    «partial» g x i = ∑ j : Fin 3, (dc i g j : ℝ)*word x (dl g j) := by
  cases g <;> simp [«partial»,word,dc,dl,Fin.sum_univ_succ] <;>
    split_ifs <;> ring

abbrev Choice (G : List (Gate V)) := Fin G.length × Fin 3 × Fin 3

def coef (G : List (Gate V)) (i : V) (p : Choice G) : ℤ :=
  -2 * rc (G.get p.1) p.2.1 * dc i (G.get p.1) p.2.2

def part (G : List (Gate V)) (p : Choice G) : List V :=
  rl (G.get p.1) p.2.1 ++ dl (G.get p.1) p.2.2

theorem small_coef (G : List (Gate V)) (i : V) (p : Choice G) : |coef G i p| ≤ 2 := by
  have h (g : Gate V) (j : Fin 3) : |rc g j| ≤ 1 := by
    cases g <;> fin_cases j <;> norm_num [rc]
  have k (g : Gate V) (j : Fin 3) : |dc i g j| ≤ 1 := by
    cases g <;> fin_cases j <;> simp [dc] <;> split <;> norm_num
  rw [coef,abs_mul,abs_mul]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (h _ _) (abs_nonneg (-2))) (k _ _)
    (abs_nonneg _) (by positivity)).trans (by norm_num)

omit [DecidableEq V] in
theorem short_part (G : List (Gate V)) (p : Choice G) : (part G p).length ≤ 3 := by
  have h (g : Gate V) (j : Fin 3) : (rl g j).length ≤ 2 := by
    cases g <;> fin_cases j <;> simp [rl]
  have k (g : Gate V) (j : Fin 3) : (dl g j).length ≤ 1 := by
    cases g <;> fin_cases j <;> simp [dl]
  rw [part,List.length_append]
  exact Nat.add_le_add (h _ _) (k _ _)

theorem gradient_expansion (G : List (Gate V)) (x : V → ℝ) (i : V) :
    -gradient G x i = ∑ p : Choice G, (coef G i p : ℝ)*word x (part G p) := by
  have get (f : Gate V → ℝ) : (G.map f).sum = ∑ j : Fin G.length, f (G.get j) := by
    rw [← List.sum_ofFn]
    have e : List.ofFn (fun j : Fin G.length => f (G.get j)) = G.map f := by
      apply List.ext_getElem <;> simp
    rw [e]
  rw [gradient,get,← Finset.sum_neg_distrib,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [residual_eq,partial_eq,mul_assoc,Finset.sum_mul,Finset.mul_sum,← Finset.sum_neg_distrib,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [← mul_assoc,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro v _
  simp [coef,part,word]
  ring

end VertexDecision.RealSystem
