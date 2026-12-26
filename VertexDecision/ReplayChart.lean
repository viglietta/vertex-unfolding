import VertexDecision.LibraryData
import VertexDecision.AtlasSource

noncomputable section
namespace VertexDecision.Trace.Build
open Cap Scan Tilt RealSystem
open scoped Classical
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option Elab.async false

namespace Atlas

def Data.Agrees.codes {a : Data} (h : a.Agrees) : Tokens where
  translate := a.translate
  needed := a.needed
  translates i := by rw [h.2.2.1]; exact tokens.translates i
  agrees i p b := by rw [h.2.2.2]; exact tokens.agrees i p b

variable {V : Type} [Fintype V] [Enumeration V] (t : ETR.Formula V) {a : Data} (h : a.Agrees)

def readout := compile t h.codes a.book a.connections

theorem readout_ok :
    let z := readout t h
    Represents (Reduction.generate t).equations z.1 ∧ z.2 ≤ inputBase*(inputLength t)^6 := by
  unfold readout
  rw [h.1,h.2.1]
  exact compiled t h.codes

end Atlas

namespace Skeleton

variable {U K : Type} [Fintype U] [Fintype K] [Nonempty U] (G : Skeleton U K)
variable {s : ℝ} (h : Tiny s) [DecidableEq G.Panels] [DecidableEq (G.kit h).Flag]

def draw (o : (G.kit h).Flag) (es : List G.Arm) (d : Constants)
    (C : (G.kit h).Flag → P2) :=
  let A := G.kit h
  let step := Scan.history A.pins o es
  let M := Pins.spun C d.rotation
  let F := Scan.normalRun A.pins.owner M d.signs d.spread o.1 (fun x => (step.1 x).2.1)
    (fun x => (step.1 x).2.2.2)
  ((C,M,F.1),step.2+F.2+inspect (Fintype.card A.Flag) (Fintype.card G.Panels) es.length d.signs.card)

theorem draw_eq (o : (G.kit h).Flag) (es : List G.Arm) (d : Constants)
    (C : (G.kit h).Flag → P2)
    (e : C = (G.chart h o es d.signs d.rotation d.spread).1) :
    G.draw h o es d C = G.chartRun h o es d.signs d.rotation d.spread := by
  have j := (G.chartRun_ok h o es d.signs d.rotation d.spread).1
  rw [e,← j]
  rfl

end Skeleton
end VertexDecision.Trace.Build
