import VertexDecision.Occupancy

namespace VertexDecision.Trace.Build
open VertexDecision.Array

variable {n m : ℕ} {r : RodKind} {l : Bool} {h m' : ℝ} {long : Bool}

def suited : RodKind → Descriptor → Prop
  | r, .link => r = .hinge
  | r, .plank _ | r, .pendant => r = .bar
  | _, _ => True

theorem suited.pair {a b : Descriptor} (x : suited r a) (y : suited r b) :
    a.Compatible b := by
  cases a <;> cases b <;> simp [Descriptor.Compatible,suited] at x y ⊢ <;> grind

theorem branch_suited (i : Branch r l) : suited r (Branch.desc h m' long i) := by
  rcases i with a|a
  · trivial
  cases r <;> simp only [Branch.desc,Head.desc,Head.profile]
  all_goals first | trivial | split_ifs <;> trivial

theorem compatible (Q : Fin m → Equation (Fin n)) (k : ℝ) (e : Edges Q) :
    (describe Q k ((graph Q).left e)).Compatible (describe Q k ((graph Q).right e)) := by
  rcases e with a|⟨p,i⟩|e
  · trivial
  · apply suited.pair (r := p.kind) _ (branch_suited i)
    simp only [graph,leftEnd,grow]
    cases Branch.parent i
    · trivial
    · exact branch_suited _
  · trivial

end VertexDecision.Trace.Build
