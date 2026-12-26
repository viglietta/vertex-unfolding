import VertexDecision.Size
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

namespace VertexDecision.RealSystem

inductive Gate (V : Type)
  | one (x : V)
  | add (x y z : V)
  | mul (x y z : V)

variable {V W : Type}

def Gate.holds (w : V → ℝ) : Gate V → Prop
  | .one x => w x = 1
  | .add x y z => w x + w y = w z
  | .mul x y z => w x * w y = w z

def Gate.rename (f : V → W) : Gate V → Gate W
  | .one x => .one (f x)
  | .add x y z => .add (f x) (f y) (f z)
  | .mul x y z => .mul (f x) (f y) (f z)

theorem Gate.correct (w : W → ℝ) (f : V → W) (g : Gate V) :
    (g.rename f).holds w ↔ g.holds (w ∘ f) := by cases g <;> rfl

def Solves (G : List (Gate V)) (w : V → ℝ) := ∀ g ∈ G, g.holds w

def Bounded (w : V → ℝ) (B : ℝ) := ∀ i, |w i| ≤ B

theorem rename_iff (g : List (Gate V)) (f : V → W) (w : W → ℝ) :
    Solves (g.map (Gate.rename f)) w ↔ Solves g (w ∘ f) := by
  simp [Solves,Gate.correct]

theorem join_iff (g h : List (Gate V)) (w : V → ℝ) :
    Solves (g++h) w ↔ Solves g w ∧ Solves h w := by
  simp only [Solves,List.mem_append,or_imp,forall_and]

end VertexDecision.RealSystem
