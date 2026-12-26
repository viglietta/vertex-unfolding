import VertexDecision.Source
import VertexDecision.Upper

namespace VertexDecision.RealSystem.Circuit
open ETR

variable {A : Type}

@[simp] theorem one_cost : (one : Circuit A).cost = 2 := by
  change Fintype.card Unit + 1 = 2
  simp

@[simp] theorem zero_cost : (zero : Circuit A).cost = 2 := by
  change Fintype.card Unit + 1 = 2
  simp

@[simp] theorem choose_cost : (choose : Circuit A).cost = 1 := by
  change Fintype.card Unit + 0 = 1
  simp

theorem number_cost (n l : ℕ) (small : n < 2^l) : (number n : Circuit A).cost ≤ 2+6*l := by
  induction l generalizing n with
  | zero =>
    have h : n = 0 := by norm_num at small; omega
    rw [h,number]
    simp
  | succ l ih =>
    rw [number]
    rw [pow_succ] at small
    have p := ih (n/2) (by omega)
    split
    · simp
    · split
      · rw [unary_cost]; omega
      · rw [binary_cost,unary_cost,one_cost]; omega

theorem integer_cost (n : ℤ) (l : ℕ) (small : |n| < 2^l) :
    (integer n : Circuit A).cost ≤ 6*(l+1) := by
  have p := number_cost (A := A) n.natAbs l (by
    have h : (n.natAbs:ℤ) < 2^l := by simpa using small
    exact_mod_cast h)
  cases n with
  | ofNat n => simp only [integer]; change (number n : Circuit A).cost ≤ _ at p; omega
  | negSucc n =>
    simp only [integer,binary_cost,zero_cost]
    change (number (n+1) : Circuit A).cost ≤ _ at p
    omega

theorem term_cost {l : ℕ} (t : Term A) (small : t.bounded l) :
    (term t).cost ≤ t.size * (6*(l+1)) := by
  induction t with
  | var _ => change Fintype.card Empty + 0 ≤ 1 * (6*(l+1)); simp
  | int n => rw [Term.size,one_mul]; exact integer_cost n l small
  | sub a b ia ib | add a b ia ib | mul a b ia ib =>
    simp only [term,binary_cost,Term.size,add_mul,one_mul]
    have := ia small.1
    have := ib small.2
    omega

def bits (l : ℕ) : Formula A → Prop
  | .const _ => True
  | .eq a b | .le a b | .lt a b => a.bounded l ∧ b.bounded l
  | .and a b | .or a b => bits l a ∧ bits l b

theorem test_cost {l : ℕ} (t : Formula A) (small : bits l t) :
    (test t).cost ≤ t.size * (6*l+12) := by
  induction t with
  | const b => cases b <;> simp [test,Formula.size]
  | eq a b | le a b | lt a b =>
    have p := term_cost a small.1
    have q := term_cost b small.2
    simp [test,binary_cost,unary_cost,Formula.size,add_mul,mul_add] at p q ⊢
    omega
  | and a b ia ib | or a b ia ib =>
    simp only [test,binary_cost,unary_cost,Formula.size,add_mul,one_mul]
    have := ia small.1
    have := ib small.2
    omega

theorem compile [Fintype A] {l : ℕ} (t : Formula A) (small : bits l t) :
    (Fintype.card (A ⊕ (test t).Var) + (test t).system.length ≤
      Fintype.card A + t.size * (6*l+12) + 1) ∧
    ((∃ x, t.eval x) ↔ ∃ w, Solves (test t).system w) := by
  refine ⟨?_,reduce t⟩
  rw [Fintype.card_sum,system,List.length_cons]
  have p := test_cost t small
  unfold cost at p
  omega

end VertexDecision.RealSystem.Circuit
