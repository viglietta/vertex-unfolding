import VertexDecision.Kit
import VertexDecision.Descriptor

namespace VertexDecision.Trace.Build

def Descriptor.Compatible : Descriptor → Descriptor → Prop
  | .link, .plank _ | .link, .pendant | .plank _, .link | .pendant, .link => False
  | _, _ => True

structure Skeleton (U K : Type) where
  graph : Cap.Links U K
  tree : graph.Tree
  kind : U → Descriptor
  valid : ∀ u, (kind u).admissible
  socket : K ⊕ K → Socket
  unique : ∀ i j, graph.endAt i = graph.endAt j → socket i = socket j → i = j
  paired : ∀ i, Matched (kind (graph.left i)) (kind (graph.right i))
    (socket (.inl i)) (socket (.inr i))

end VertexDecision.Trace.Build
