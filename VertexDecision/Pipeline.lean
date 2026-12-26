import VertexDecision.ReplayChart
import VertexDecision.StoredForward

noncomputable section
namespace VertexDecision.Trace.Build
open Scan Cap RealSystem VertexDecision.Array
open scoped Classical
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 4096
set_option maxHeartbeats 220000
set_option Elab.async false

variable {a : Atlas.Data} (h : a.Agrees) (d : Constants)
variable {V : Type} [Fintype V] [Enumeration V] (t : ETR.Formula V)

def drawBoard {m n : ℕ} (Q : Fin m → Equation (Fin n))
    (z : Atlas.Numbered (boards Q).Panels (boards Q).Arm Atlas.J) :=
  (boards Q).draw fixed_tiny (westAnchor Q fixed_tiny) z.arm.order d
    (fun x => Atlas.position z.output (Atlas.ident Q x.1) (Atlas.key Q x))

theorem drawBoard_eq {m n : ℕ} (Q : Fin m → Equation (Fin n))
    (z : Atlas.Numbered (boards Q).Panels (boards Q).Arm Atlas.J) (e : Atlas.Represents Q z) :
    drawBoard d Q z =
      (boards Q).chartRun fixed_tiny (westAnchor Q fixed_tiny) (order (armId Q))
        d.signs d.rotation d.spread := by
  unfold drawBoard
  rw [e.edges]
  exact Skeleton.draw_eq _ _ _ _ _ _ (funext (e.xy d))

def startBoard :=
  let Q := (Reduction.generate t).equations
  let z := Atlas.readout t h
  let y := drawBoard d Q z.1
  (y.1,Reduction.work t + gridWork Q + y.2)

theorem startBoard_eq : startBoard h d t = front t d := by
  dsimp only [startBoard,front]
  rw [drawBoard_eq d _ _ (Atlas.readout_ok t h).1]

def pipeline :=
  let Q := (Reduction.generate t).equations
  let x := startBoard h d t
  let y := storedAssembly (boardPins Q) (flagId Q) (armId Q)
    x.1.1 x.1.2.1 x.1.2.2 d.bits (area (inputLength t))
  (y.1,(x.2+y.2)+(Atlas.readout t h).2)

theorem pipeline_eq : pipeline h d t =
    ((storedRun d t).1,(storedRun d t).2 + (Atlas.readout t h).2) := by
  dsimp only [pipeline,storedRun]
  rw [startBoard_eq]

end VertexDecision.Trace.Build
