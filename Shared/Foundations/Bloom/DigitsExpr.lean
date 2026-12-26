import Bloom.LogicBase

namespace Bloom.Digits

inductive Expr (m : Nat) where
  | leaf (i : Sum (Fin m) (Fin m))
  | const (b : Bool)
  | conj (p q : Expr m)
  | disj (p q : Expr m)
  | neg (p : Expr m)
  deriving Repr

namespace Expr
variable {m : Nat}

def eval (x y : Logic.Word m) : Expr m → Bool
  | .leaf (.inl i) => x i
  | .leaf (.inr j) => y j
  | .const b => b
  | .conj p q => eval x y p && eval x y q
  | .disj p q => eval x y p || eval x y q
  | .neg p => !(eval x y p)

def nodes : Expr m → Nat
  | .leaf _ | .const _ => 1
  | .conj p q | .disj p q => 1 + nodes p + nodes q
  | .neg p => 1 + nodes p

theorem nodes_pos (p : Expr m) : 0 < nodes p := by
  cases p <;> simp only [nodes] <;> omega

end Expr
end Bloom.Digits
