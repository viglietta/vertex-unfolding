import VertexDecision.Quadratic

noncomputable section
namespace VertexDecision.RealSystem

variable {V : Type}

def residual (g : Gate V) (x : V → ℝ) : ℝ :=
  match g with
  | .one a => x a-1
  | .add a b c => x a+x b-x c
  | .mul a b c => x a*x b-x c

def «partial» [DecidableEq V] (g : Gate V) (x : V → ℝ) (i : V) : ℝ :=
  match g with
  | .one a => if a = i then 1 else 0
  | .add a b c =>
    (if a = i then 1 else 0)+(if b = i then 1 else 0)-(if c = i then 1 else 0)
  | .mul a b c =>
    (if a = i then 1 else 0)*x b+x a*(if b = i then 1 else 0)-(if c = i then 1 else 0)

def gradient [DecidableEq V] (G : List (Gate V)) (x : V → ℝ) (i : V) : ℝ :=
  (G.map (fun g => 2*residual g x*«partial» g x i)).sum

def sumSquares (G : List (Gate V)) (x : V → ℝ) : ℝ :=
  (G.map (fun g => (residual g x)^2)).sum

def moment [Fintype V] (x : V → ℝ) : ℝ := ∑ i, (x i)^6

def energy [Fintype V] (G : List (Gate V)) (x : V → ℝ) (t : ℝ) : ℝ :=
  moment x + t*sumSquares G x

end VertexDecision.RealSystem
