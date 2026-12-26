import VertexDecision.GridLabels

namespace VertexDecision.Trace.Build
open Lock.Plate VertexDecision.Array

variable {m n : ℕ} (Q : Fin m → Equation (Fin n))

def coded : Main Q → Library.Idx
  | .inl g =>
    let l := edgeLabel Q (node g.1) (padAt g)
    .inl (l (advance (padAt g) .bottom),l (advance (padAt g) .right),
      l (advance (padAt g) .top),l (advance (padAt g) .left))
  | .inr ⟨p,i⟩ => .inr (p.dev.test,p.dev.long,⟨_,_,i⟩)

theorem coded_ok (k : ℝ) (x : Main Q) : Library.kind k (coded Q x) = describe Q k x := by
  rcases x with g|⟨p,i⟩
  · simp only [coded,Library.kind,label_eq,describe,latticeDesc]
  · rfl

def hostAt (L : ℕ) (v : Node) (h : v.used L) : Spine.Body L :=
  match v with
  | .main i j => .inl (⟨i,Nat.lt_succ_of_le h.1⟩,⟨j,Nat.lt_succ_of_le h.2⟩)
  | .aux i j => .inr (⟨i,h.1⟩,⟨j,h.2⟩)

theorem hostAt_node (L : ℕ) (v : Node) (h : v.used L) : node (hostAt L v h) = v := by
  cases v <;> rfl

theorem owner_eq_code (t : Tap Q) :
    t.owner = hostAt (n+3*m) t.port.owns (Port.support t.use) :=
  node_unique (t.owner_eq.trans (hostAt_node _ _ _).symm)

end VertexDecision.Trace.Build
