import Blooming.Machine
import Bloom.DigitsExpr

namespace Bloom.MachineGraph
open Complexity SAT
open Digits (Expr)
variable {n m : Nat}
abbrev Bank (n : Nat) := Fin (n+2) → Expr (n+2)
def left (n : Nat) : Bank n := fun i => .leaf (.inl i)
def right (n : Nat) : Bank n := fun i => .leaf (.inr i)
def value (x y : Node n) (v : Bank n) : Node n := fun i => Expr.eval x y (v i)
def readE (v : Bank n) (i : Nat) := if h : i < n then v ⟨i+2,by omega⟩ else .const false

def litE (u : Nat → Expr m) (a : Literal) :=
  if a.positive then u a.var else .neg (u a.var)
def clauseE (u : Nat → Expr m) : Clause → Expr m
  | [] => .const false
  | a::l => .disj (litE u a) (clauseE u l)
def cnfE (u : Nat → Expr m) : CNF → Expr m
  | [] => .const true
  | a::l => .conj (clauseE u a) (cnfE u l)

def eqE (u v : Expr m) := Expr.disj (.conj u v) (.conj (.neg u) (.neg v))
def allE (u : Fin m → Expr m) : List (Fin m) → Expr m
  | [] => .const true
  | i::l => .conj (u i) (allE u l)
def sameE (a b : Bank n) := allE (fun i => eqE (a i) (b i)) (List.finRange _)
def special (a : Bank n) (x : Node n) := sameE a (fun i => .const (x i))
def plainE (a : Bank n) := Expr.conj (.neg (a (tagS n))) (.neg (a (tagT n)))
def validE (a : Bank n) := Expr.disj (special a (start n))
  (.disj (special a (stop n)) (plainE a))
def edgeE (I F : CNF) (a b : Bank n) := Expr.disj
  (.conj (special a (start n)) (.conj (plainE b) (cnfE (readE b) I)))
  (.disj (.conj (plainE a) (.conj (plainE b)
    (cnfE (fun i => if i < n then readE a i else readE b (i-n)) F)))
   (.conj (plainE a) (.conj (special b (stop n)) (readE a 1))))
def circuit (I F : CNF) (n : Nat) :=
  Expr.disj (.conj (sameE (left n) (right n)) (validE (left n)))
    (.disj (edgeE I F (left n) (right n)) (edgeE I F (right n) (left n)))

theorem clause_eval (x y : Fin m → Bool) (u : Nat → Expr m) (l : Clause) :
    Expr.eval x y (clauseE u l) = evalClause (fun i => Expr.eval x y (u i)) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : a.positive <;> simp [clauseE,litE,h,Expr.eval,ih,evalClause,evalLiteral]

theorem cnf_eval (x y : Fin m → Bool) (u : Nat → Expr m) (f : CNF) :
    Expr.eval x y (cnfE u f) = evalCNF (fun i => Expr.eval x y (u i)) f := by
  induction f with
  | nil => rfl
  | cons a l ih => simp only [cnfE,Expr.eval,clause_eval,ih,evalCNF,List.all_cons]

theorem all_eval (x y : Fin m → Bool) (u : Fin m → Expr m) (l : List (Fin m)) :
    Expr.eval x y (allE u l) = true ↔ ∀ i ∈ l, Expr.eval x y (u i) = true := by
  induction l with
  | nil => simp [allE,Expr.eval]
  | cons i l ih => simp [allE,Expr.eval,ih]

variable (x y : Node n)
theorem eq_eval (a b : Expr (n+2)) :
    Expr.eval x y (eqE a b) = true ↔ Expr.eval x y a = Expr.eval x y b := by
  unfold eqE
  simp only [Expr.eval]
  cases Expr.eval x y a <;> cases Expr.eval x y b <;> decide

theorem same_eval (a b : Bank n) :
    Expr.eval x y (sameE a b) = true ↔ value x y a = value x y b := by
  simp [sameE,all_eval,eq_eval,funext_iff,value]

theorem special_eval (a : Bank n) (z : Node n) :
    Expr.eval x y (special a z) = true ↔ value x y a = z := same_eval x y a _

theorem plain_eval (a : Bank n) :
    Expr.eval x y (plainE a) = true ↔ plain (value x y a) := by
  simp [plainE,plain,Expr.eval,value]

theorem valid_eval (a : Bank n) :
    Expr.eval x y (validE a) = true ↔ Valid (value x y a) := by
  simp [validE,Valid,Expr.eval,special_eval,plain_eval]

theorem read_eval (v : Bank n) (i : Nat) :
    Expr.eval x y (readE v i) = unpack (value x y v) i := by
  by_cases h : i < n <;> simp [readE,unpack,h,Expr.eval,value]

theorem edge_eval (I F : CNF) (a b : Bank n) :
    Expr.eval x y (edgeE I F a b) = true ↔ Edge I F (value x y a) (value x y b) := by
  have r : (fun i => Expr.eval x y (if i < n then readE a i else readE b (i-n))) =
      pair (value x y a) (value x y b) := by
    funext i
    by_cases h : i < n <;> simp [pair,h,read_eval]
  simp only [edgeE,Expr.eval,Bool.or_eq_true,Bool.and_eq_true,special_eval,plain_eval,cnf_eval,
    r,read_eval,Edge]

theorem circuit_eval (I F : CNF) :
    Expr.eval x y (circuit I F n) = true ↔ Adj I F x y := by
  simp only [circuit,Expr.eval,Bool.or_eq_true,Bool.and_eq_true,same_eval,valid_eval,edge_eval]
  rfl

end Bloom.MachineGraph
