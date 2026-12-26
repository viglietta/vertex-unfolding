import VertexMachine.Lists
import VertexDecision.General

open Bloom.Search.Binary.Gen Complexity
open VertexDecision VertexDecision.Array
namespace VertexMachine
variable {n : ℕ}

def isOne : Equation (Fin n) → Bool
  | .one _ => true
  | _ => false

def isAdd : Equation (Fin n) → Bool
  | .add .. => true
  | _ => false

def arg1 : Equation (Fin n) → Fin n
  | .one i | .add i _ _ | .inv i _ => i

def arg2 : Equation (Fin n) → Fin n
  | .one i | .add _ i _ | .inv _ i => i

def arg3 : Equation (Fin n) → Fin n
  | .one i | .add _ _ i | .inv _ i => i

structure EquationTime {X : Type} (w : X → Word) {m n : X → ℕ}
    (Q : ∀ x, Fin (m x) → Equation (Fin (n x))) : Prop where
  rows : Len w m
  columns : Len w n
  one : Bit (more w m) (fun x => isOne (Q x.1 x.2))
  add : Bit (more w m) (fun x => isAdd (Q x.1 x.2))
  first : Len (more w m) (fun x => (arg1 (Q x.1 x.2)).val)
  second : Len (more w m) (fun x => (arg2 (Q x.1 x.2)).val)
  third : Len (more w m) (fun x => (arg3 (Q x.1 x.2)).val)

end VertexMachine
