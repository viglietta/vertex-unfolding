import VertexDecision.TotalCost

namespace VertexDecision.RealSystem.Circuit
open ETR
variable {A : Type}

inductive Plan (A : Type)
  | input (x : A)
  | unit
  | null
  | guess
  | single (x : Plan A) (o : Op)
  | pair (x y : Plan A) (o : Op)

namespace Plan

def make : Plan A → Circuit A
  | .input x => var x
  | .unit => one
  | .null => zero
  | .guess => choose
  | .single x op => x.make.unary op
  | .pair x y op => x.make.binary y.make op

def visits : Plan A → ℕ
  | .single x _ => x.visits + x.make.cost + 1
  | .pair x y _ => x.visits + y.visits + x.make.cost + y.make.cost + 1
  | _ => 1

theorem bound (p : Plan A) : p.visits ≤ p.make.cost^2 + 1 := by
  induction p with
  | single x o a =>
    rw [visits,make,unary_cost]
    nlinarith
  | pair x y o a b =>
    rw [visits,make,binary_cost]
    nlinarith
  | _ => exact Nat.le_add_left 1 _

def literal (n : ℕ) : Plan A :=
  if h : n = 0 then null
  else
    let b := single (literal (n/2)) .add
    if n%2 = 0 then b else pair b unit .add
termination_by n
decreasing_by omega

theorem literal_ok (n : ℕ) : (literal n : Plan A).make = number n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [literal,number]
    split
    · rfl
    · have h := ih (n/2) (by omega)
      dsimp only
      split <;> simp only [make,h]

def signed : ℤ → Plan A
  | .ofNat n => literal n
  | .negSucc n => pair null (literal (n+1)) .sub

def arith : Term A → Plan A
  | .var x => input x
  | .int z => signed z
  | .add a b => pair (arith a) (arith b) .add
  | .sub a b => pair (arith a) (arith b) .sub
  | .mul a b => pair (arith a) (arith b) .mul

theorem arith_ok (x : Term A) : (arith x).make = term x := by
  induction x with
  | int z => cases z <;> simp only [arith,signed,make,literal_ok,term,integer]
  | _ => simp only [arith,make,term, *]

def code : Formula A → Plan A
  | .const b => if b then null else unit
  | .eq a b => pair (arith a) (arith b) .sub
  | .le a b => pair (pair (arith a) (single guess .mul) .add) (arith b) .sub
  | .lt a b => pair (pair (pair (arith b) (arith a) .sub) (single guess .mul) .mul) unit .sub
  | .and a b => pair (single (code a) .mul) (single (code b) .mul) .add
  | .or a b => pair (code a) (code b) .mul

theorem code_ok (x : Formula A) : (code x).make = test x := by
  induction x with
  | const b => cases b <;> rfl
  | _ => simp only [code,make,arith_ok,test, *]

theorem time (t : Formula A) : (code t).visits ≤ (12*mass t)^2+1 := by
  apply (bound _).trans
  rw [code_ok]
  exact Nat.add_le_add_right (Nat.pow_le_pow_left (by_mass t) _) _

end Plan
end VertexDecision.RealSystem.Circuit
