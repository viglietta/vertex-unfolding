import Flare.Stack
import Flare.Sections

noncomputable section
namespace Flare.Stack
open Sections

abbrev Slot (n : ℕ) := Vertex n × Corner
abbrev Sheet (n : ℕ) := Face (Facet n) (Vertex n) Panel
abbrev Order (n : ℕ) := Vertex n → (Fin 3 ≃ Fin 3)

variable {n : ℕ}

def index : Corner → Fin 3
  | .P => 0
  | .R => 1
  | _ => 2

def tip : Fin 3 → Corner
  | 0 => .P
  | 1 => .R
  | 2 => .S

@[simp] theorem index_tip : ∀ i, index (tip i) = i := by decide
@[simp] theorem rim_tip : ∀ i, rim (tip i) := by decide
theorem tip_index : ∀ x, rim x → tip (index x) = x := by decide

def holds (o : Order n) (f : Facet n) (v : Vertex n) (x : Corner) :=
  rim x ∧ Inc f v ∧ Inc f (neighbor v (o v (index x)))

def Uses (o : Order n) : Sheet n → Slot n → Prop
  | .inl f, (v,x) => holds o f v x
  | .inr (w,s), (v,x) => w = v ∧ x ∈ vertices s

def Adjoins (o : Order n) (a b : Slot n) : Prop :=
  (a.1 = b.1 ∧ (darts a.2 b.2 ∨ darts b.2 a.2)) ∨
    (rim a.2 ∧ rim b.2 ∧ neighbor a.1 (o a.1 (index a.2)) = b.1 ∧
     neighbor b.1 (o b.1 (index b.2)) = a.1)

end Flare.Stack
