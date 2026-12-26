import VertexDecision.InitialWidth
import VertexDecision.RoofWidth
import VertexDecision.PrintedWidth

namespace VertexDecision.Scan
open Cap Cap.Pins
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

def widthBound (n b : ℕ) := initialWidth n b + roofBitsAt n b + 703 * finalBits n b

theorem width_growth {b : ℕ} (h : 1 ≤ b) (n : ℕ) :
    Growth b (widthBound n b) (widthBound n 1) 22 :=
  ((initialWidth_growth h n).add (roofBitsAt_growth h n) h).add
    ((Growth.constant b 703).mul (Growth.bound h n)) h

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R]
    [DecidableEq U] [DecidableEq K] [DecidableEq R]
    (A : Pins U K R) (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K))
    (C M : R → Tilt.P2) (F : U → Tilt.P2) (n b : ℕ)

attribute [local instance] diskDE edgeDE
open scoped Classical
attribute [local instance 2000] ordWalls ordDisks

structure Widths : Prop where
  first : StageWidths A r k C M F n b (initialWidth n b)
  second : RoofWidth A r k M F n b (compileClock A r k C M F n b).1 (routeClock A r k).1.1
  third : (printed A r k C M F n b).Width (vertices A r k) (703 * finalBits n b)

variable {A C M F n b} {task : Prop} {w : U → ℝ}

theorem widths (data : A.PricedData task n C M F w)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b) :
    Widths A r k C M F n b :=
  ⟨initial_width data capacity r k (marks A r k),roofWidth_run r k data capacity,
    printed_width r k data capacity⟩

end VertexDecision.Scan
