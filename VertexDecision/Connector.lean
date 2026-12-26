import VertexDecision.TenShape

noncomputable section
namespace VertexDecision.Ten.Connector
open Flare
variable {L r q : ℝ}

def plate (L r q : ℝ) : Fin 10 → V2
  | 0 => (-2*L-1,-2*L*r-3/2*r)
  | 1 => (-2*L,-2*L*r)
  | 2 => (0,0)
  | 3 => (L,-L*q)
  | 4 => (L+1,-L*q-3/2*q)
  | 5 => (L+1,-5/2*L+L*q+3/2*q)
  | 6 => (L,-5/2*L+L*q)
  | 7 => (0,-5/2*L)
  | 8 => (-2*L,-5/2*L+2*L*r)
  | _ => (-2*L-1,-5/2*L+2*L*r+3/2*r)

structure Fit (L r q : ℝ) : Prop where
  big : 40000 ≤ L
  lo : 1149/1000 < 2*L*r
  hi : 2*L*r < 2
  lo' : 1149/1000 < L*q
  hi' : L*q < 2
  p : 0 < r
  u : r ≤ 1/20000
  p' : 0 < q
  u' : q ≤ 1/20000

def long (L : ℝ) := (23/20-17/10/L)/(2*L+2)
def short (L : ℝ) := (37/20-11/10/L)/(L+2)

theorem design (big : 40000 ≤ L) :
    Fit L (long L) (short L) ∧
    574/1000 ≤ L*long L ∧ 574/1000 ≤ L*short L ∧
    (2*L+2)*(17/20/L)-9/20 = 12/5-(2*L+2)*long L ∧
    (2*L+2)*(11/20/L)+(3/20+3/5/L) = 12/5-(2*L+2)*long L ∧
    (L+2)*(11/20/L) = 12/5-(L+2)*short L := by
  have p : 0 < L := by linarith
  have a : 2*L*long L = (23/10*L-17/5)/(2*L+2) := by
    unfold long; field_simp; ring
  have b : L*short L = (37/20*L-11/10)/(L+2) := by
    unfold short; field_simp
  have q : 1149/1000 < 2*L*long L := by rw [a,lt_div_iff₀ (by positivity)]; linarith
  have r : 1149/1000 < L*short L := by rw [b,lt_div_iff₀ (by positivity)]; linarith
  have u : 2*L*long L < 2 := by rw [a,div_lt_iff₀ (by positivity)]; linarith
  have v : L*short L < 2 := by rw [b,div_lt_iff₀ (by positivity)]; linarith
  have x := pos_of_mul_pos_right (lt_trans (by norm_num : (0:ℝ) < 1149/1000) q)
    (by positivity : 0 ≤ 2*L)
  have y := pos_of_mul_pos_right (lt_trans (by norm_num : (0:ℝ) < 1149/1000) r) p.le
  refine ⟨⟨big,q,u,r,v,x,?_,y,?_⟩,by linarith,by linarith,?_,?_,?_⟩
  · linarith only [u,mul_le_mul_of_nonneg_right big x.le]
  · linarith only [v,mul_le_mul_of_nonneg_right big y.le]
  all_goals simp only [long,short]; field_simp; ring
end VertexDecision.Ten.Connector
