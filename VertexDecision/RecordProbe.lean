import VertexDecision.RecordTable
import VertexDecision.RoofReady
import VertexDecision.TrialPeak

namespace VertexDecision.DiskSection.Alg.Data

variable {A B D E F : Type} [DecidableEq A] [DecidableEq B] [DecidableEq D] [DecidableEq E]
  [DecidableEq F] [Fintype (Site A B D)] [Fintype (Tile F D)]

structure Result (a : Data A B D E F) (vs : List (A ⊕ B)) (task : Prop) (bits : ℕ) : Prop where
  vertices : ∀ x, x ∈ a.names vs
  faces : ∀ f, f ∈ a.tiles
  rows : ∀ f, (a.outputRow f).Nodup
  coords : ETR.CoordBound (a.outputPoint (a.names vs)) bits
  correct : ∃ adj, Encodes task (a.outputPoint (a.names vs))
    (fun f v => v ∈ a.outputRow f) adj

end VertexDecision.DiskSection.Alg.Data
