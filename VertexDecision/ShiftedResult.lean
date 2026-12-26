import VertexDecision.Intermediate
import VertexDecision.ShiftedWidth

noncomputable section
namespace VertexDecision.Trace.Build
open RealSystem Cap Scan
open scoped Classical
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 350000

variable {V : Type} [Fintype V] [Enumeration V]

def shifted (d : Constants) (t : ETR.Formula V) : Prop :=
  let Q := (Reduction.generate t).equations
  let x := (front t d).1
  let b := area (inputLength t)
  Prefixes (boardPins Q) (armId Q) x.2.1 x.2.2
    (sampled (Pins.precision (Pins.fixedBits d.bits b) b) 3) (roofBitsAt d.bits b)

theorem Ready.shifted_ok {d : Constants} (h : Ready d) (t : ETR.Formula V) :
    shifted d t := by
  dsimp only [shifted]
  rw [(front_ok t d).1]
  exact sample_prefixes (armId _) (h t) (count_by_length t)

end VertexDecision.Trace.Build
