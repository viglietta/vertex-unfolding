import VertexDecision.DistanceRun

noncomputable section
namespace VertexDecision.RealSystem.Circuit
open ETR

variable {A : Type} {x : A → ℝ} {l b d i j : ℕ}
    {a v : ℝ} {c e : Circuit A}

def ceiling (d i : ℕ) : ℝ := 2^(d*i)

theorem ceiling_le (h : i ≤ j) : ceiling d i ≤ ceiling d j :=
  pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ h)

theorem ceiling_one : 1 ≤ ceiling d i := one_le_pow₀ (by norm_num)

theorem ceiling_room (p : 1 ≤ d) :
    2 * ceiling d i * ceiling d j ≤ ceiling d (i+j+1) := by
  rw [mul_assoc,ceiling,ceiling,ceiling,← pow_add,← Nat.mul_add,Nat.mul_add d (i+j) 1,
    Nat.mul_one,pow_add,mul_comm]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by norm_num) (by omega)) (by positivity)

theorem ceiling_sum (p : 1 ≤ d) :
    ceiling d i + ceiling d j ≤ ceiling d (i+j+1) := by
  have s := ceiling_one (i:=i) (d:=d)
  have t := ceiling_one (i:=j) (d:=d)
  apply le_trans _ (ceiling_room p)
  nlinarith only [s,t]

theorem Limited.combine (o : Op) (p : 1 ≤ d)
    (h : c.Limited x a (ceiling d i)) (k : e.Limited x v (ceiling d j)) :
    (c.binary e o).Limited x (o.eval a v) (ceiling d (i+j+1)) := by
  refine (h.weaken (ceiling_le (by omega : i ≤ i+j+1))).binary
    (k.weaken (ceiling_le (by omega : j ≤ i+j+1))) _ ?_
  cases o with
  | add => exact (abs_add_le _ _).trans ((add_le_add h.1 k.1).trans (ceiling_sum p))
  | sub => exact (abs_sub _ _).trans ((add_le_add h.1 k.1).trans (ceiling_sum p))
  | mul =>
    rw [Op.eval,abs_mul]
    have q : 0 ≤ ceiling d i := zero_le_one.trans ceiling_one
    have r : 0 ≤ ceiling d j := zero_le_one.trans ceiling_one
    refine (mul_le_mul h.1 k.1 (abs_nonneg _) q).trans (le_trans ?_ (ceiling_room p))
    nlinarith only [q,r]

theorem inputs_le : (2:ℝ)^b ≤ ceiling (b+l+1) (i+1) := by
  have g := ceiling_le (d:=b+l+1) (by omega : 1 ≤ i+1)
  rw [ceiling,Nat.mul_one] at g
  exact (pow_le_pow_right₀ (by norm_num) (by omega : b ≤ b+l+1)).trans g

theorem limited_term (t : Term A) (bits : t.bounded l) (bound : Bounded x (2^b)) :
    (term t).Limited x (t.eval x) (ceiling (b+l+1) t.size) := by
  induction t with
  | var i => exact limited_var _ ((bound i).trans (inputs_le (i:=0)))
  | int n =>
    change |n| < (2:ℤ)^l at bits
    have z : |(n:ℝ)| < (2:ℝ)^l := by exact_mod_cast bits
    apply limited_integer
    rw [Term.size,ceiling,Nat.mul_one]
    exact z.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  | add _ _ u v => exact Limited.combine .add (by omega) (u bits.1) (v bits.2)
  | sub _ _ u v => exact Limited.combine .sub (by omega) (u bits.1) (v bits.2)
  | mul _ _ u v => exact Limited.combine .mul (by omega) (u bits.1) (v bits.2)

end VertexDecision.RealSystem.Circuit
