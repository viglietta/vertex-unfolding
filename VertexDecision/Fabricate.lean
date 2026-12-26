import VertexDecision.Printed
import VertexDecision.OutputSize

namespace VertexDecision.Scan
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 4096
set_option maxHeartbeats 480000

open Cap Cap.Pins Cap.Patch Cap.Outline

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R]
    [DecidableEq U] [DecidableEq K] [DecidableEq R]
    (A : Pins U K R) (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K))
    (C M : R → Tilt.P2) (F : U → Tilt.P2) (n b : ℕ)

attribute [local instance] diskDE edgeDE

def fabricate : Table := (printed A r k C M F n b).serialize (vertices A r k)

open scoped Classical
attribute [local instance 2000] ordWalls ordDisks
variable {A C M F n b} {task : Prop} {w : U → ℝ}

 

theorem fabricate_ok (data : A.PricedData task n C M F w)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b) :
    let y := fabricate A r k C M F n b
    y.Describes task (finalBits n b) ∧ y.Small b := by
  have p := printed_ok r k data capacity
  have s := natural_size A (marks A r k) capacity
  refine ⟨p.describe,?_,?_⟩
  · exact (congrArg (· + 330489) p.count.1).trans_le s.1
  · exact (congrArg (· + 185670) p.count.2).trans_le s.2

end VertexDecision.Scan
