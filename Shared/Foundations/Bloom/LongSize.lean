import Bloom.LongExpr

namespace Bloom.Long
open Logic (Word)
open Digits (Expr)
variable {k m : Nat}

def constants : Expr m → Nat
  | .const _ => 1
  | .leaf _ => 0
  | .neg x => constants x
  | .conj x y | .disj x y => constants x + constants y

theorem rows_exact {g : Nat} (r : Nat → Digits.Var m g) (n : Nat) (p : Expr m) :
    (Expr.rows r n p).length + 3*constants p = 4*p.nodes := by
  induction p generalizing n with
  | const b | leaf b => rfl
  | neg p ih =>
    rw [Expr.rows,List.length_append,Digits.gate_length,Expr.nodes,constants]
    specialize ih (n+1)
    omega
  | conj p q hp hq | disj p q hp hq =>
    rw [Expr.rows,List.length_append,List.length_append,Digits.gate_length,Expr.nodes,constants]
    specialize hp (n+1)
    specialize hq (n+1+p.nodes)
    omega

theorem variables_formula (p : Expr m) (i j : Fin m) :
    Logic.N (p.test i j) + 6*constants p = 4*m + 3 + 10*p.nodes := by
  change 4*m + 1 + (Digits.auxiliaries p.nodes p.cnf.length).length + _ = _
  rw [Digits.aux_length, Expr.cnf, List.length_append]
  have h := rows_exact p.wire 0 p
  have l : (Digits.unit (p.wire 0) true).length = 1 := rfl
  rw [l]
  omega

def ConstW (v : Wires k m) (n : Nat) := ∀ i, constants (v i) = n

theorem same_constants (x y : Expr m) :
    constants (same x y) = 2*(constants x + constants y) := by
  simp only [same, constants]
  omega

theorem equal_constants {x y : Wires k m} {a b : Nat} (hx : ConstW x a) (hy : ConstW y b) :
    constants (equal x y) = 2*k*(a+b)+1 := by
  induction k with
  | zero => simp [equal,constants]
  | succ k ih =>
    rw [equal,constants,same_constants,hx,hy,
      ih (x := fun i => x i.succ) (y := fun i => y i.succ)
         (fun i => hx _) (fun i => hy _)]
    grind

theorem inc_constants {x y : Wires k m} (hx : ConstW x 0) (hy : ConstW y 0) {c : Expr m}
    (hc : constants c = 0) : constants (inc x y c) = 0 := by
  induction k generalizing c with
  | zero => rw [inc,constants,hc]
  | succ k ih =>
    rw [inc,constants,same_constants,same_constants,constants,hx,hy,hc,
      ih (x := fun i => x i.succ) (y := fun i => y i.succ)
        (fun i => hx _) (fun i => hy _) (by rw [constants,constants,hx,hy])]

theorem start_constants {x y : Wires (k+1) m} (hx : ConstW x 0) (hy : ConstW y 0) :
    constants (inc x y (.const true)) = 2 := by
  rw [inc,constants,same_constants,same_constants,constants,constants,hx,hy,
    inc_constants (x := fun i => x i.succ) (y := fun i => y i.succ)
      (fun i => hx _) (fun i => hy _) (by rw [constants,constants,hx,hy])]

theorem fixed_const (v : Word m) : ConstW (fixed v) 1 := fun _ => rfl

theorem normal_constants {x : Bundle k} (hx : ConstW x 0) : constants (normalE x) = 0 := by
  rw [normalE,constants,constants,constants,hx,hx]

theorem valid_constants {x : Bundle k} (hx : ConstW x 0) :
    constants (validE x) = 4*(k+2)+2 := by
  simp only [validE, constants, equal_constants hx (fixed_const _), normal_constants hx]
  omega

theorem next_constants {x y : Bundle (k+1)} (hx : ConstW x 0) (hy : ConstW y 0) :
    constants (nextE x y) = 8*(k+1+2)+6 := by
  have h := start_constants (x := payload x) (y := payload y)
    (fun i => hx _) (fun i => hy _)
  simp only [nextE, constants, equal_constants hx (fixed_const _),
    equal_constants hy (fixed_const _), normal_constants hx, normal_constants hy,h]
  omega

theorem expr_constants (k : Nat) (pos : 0 < k) : constants (expr k) = 20*k+55 := by
  cases k with
  | zero => contradiction
  | succ k =>
    have hx : ConstW (left (k+1+2)) 0 := fun _ => rfl
    have hy : ConstW (right (k+1+2)) 0 := fun _ => rfl
    simp only [expr, constants, equal_constants hx hy, valid_constants hx,
      next_constants hx hy, next_constants hy hx]
    omega

theorem variable_count (k : Nat) (pos : 0 < k) : Logic.N (test k) = 1664*k+2391 := by
  have h := variables_formula (expr k) 0 (Fin.succ 0)
  have g := gate_count k pos
  have c := expr_constants k pos
  unfold test
  omega

end Bloom.Long
