import VertexDecision.General

namespace VertexDecision.RealSystem.Circuit
open ETR

variable {V : Type}

def digits (a : ℤ) := a.natAbs.log2+1

theorem digits_bound (a : ℤ) : |a| < 2^digits a := by
  rw [← Int.natCast_natAbs]
  exact_mod_cast (show a.natAbs < 2^digits a from Nat.lt_log2_self)

def weight : Term V → ℕ
  | .var _ => 1
  | .int z => digits z+1
  | .add p q | .sub p q | .mul p q => weight p + weight q + 1

def mass : Formula V → ℕ
  | .const _ => 1
  | .eq p q | .le p q | .lt p q => weight p + weight q + 1
  | .and p q | .or p q => mass p + mass q + 1

theorem by_weight (p : Term V) : (term p).cost ≤ 6 * weight p := by
  induction p with
  | var _ => change Fintype.card Empty + 0 ≤ 6 * 1; simp
  | int z => exact integer_cost _ _ (digits_bound z)
  | sub a b ia ib | add a b ia ib | mul a b ia ib =>
    simp only [term,binary_cost,weight]
    omega

theorem by_mass (p : Formula V) : (test p).cost ≤ 12 * mass p := by
  induction p with
  | const b => cases b <;> simp [test,mass]
  | eq a b | le a b | lt a b =>
    have x := by_weight a
    have y := by_weight b
    simp only [test,binary_cost,unary_cost,one_cost,choose_cost,mass]
    omega
  | and a b ia ib | or a b ia ib =>
    simp only [test,binary_cost,unary_cost,mass]
    omega

def length [Fintype V] (t : Formula V) := Fintype.card V + mass t

theorem linear_size [Fintype V] [Enumeration V] (t : Formula V) :
    (Reduction.generate t).side ≤ 416+295*(12*length t + 1) := by
  apply (Reduction.translate_size _).trans
  rw [Fintype.card_sum,system,List.length_cons,length]
  have p := by_mass t
  unfold cost at p
  omega

end VertexDecision.RealSystem.Circuit
