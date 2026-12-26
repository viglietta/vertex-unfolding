import VertexDecision.UniversalStationTimeOrigin

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.StationTime
open Flare Trace Trace.Build Tilt TileTime
open VertexDecision.Array (Equation)
open Param (constant negQ)
open VertexDecision.Universal.Lattice.Time (Point)
open scoped Classical

set_option maxHeartbeats 550000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A : Type} {w : A → Word} {u : A → ℤ} {p q : A → P2}
  {d e s L : A → ℚ} {i j : A → ℕ}


variable {n m : ℕ} {Q : Fin m → Equation (Fin n)}

def flag (l up : Bool) (i : Bar.Node) :=
  Brace.set (.bar l) (.rack up i) (Brace.adjust (.bar l) (.rack up i) false)

def mask (l up : Bool) (i : Bar.Node) :=
  Brace.mode up i (if i = .stem then false else flag l up (Bar.parent i))
    (flag l up (Brace.after i))

theorem flag_eq {u : ℤ} (h : 0 < u) (a : Brace.Job Q) (up : Bool) (i : Bar.Node) :
    Beam.finalSense (a.tile h up i) = flag a.long up i := rfl

theorem incoming_eq {u : ℤ} (h : 0 < u) (a : Brace.Job Q) (up : Bool) (i : Bar.Node) :
    Beam.finalSense (a.incoming h up i) =
      if i = .stem then false else flag a.long up (Bar.parent i) := by
  rw [Brace.Job.incoming]
  split <;> rfl

theorem mask_eq {u : ℤ} (h : 0 < u) (a : Brace.Job Q) (up : Bool) (i : Bar.Node) :
    a.mask (Beam.finalSense (h:=h)) up i = mask a.long up i := by
  rw [Brace.Job.mask,incoming_eq,flag_eq]
  rfl

theorem inlet_eq {u : ℤ} (h : 0 < u) (a : Brace.Job Q) (up : Bool) :
    (!Beam.finalSense (a.tile h up .inlet)) = true := rfl

end VertexDecision.Universal.StationTime
