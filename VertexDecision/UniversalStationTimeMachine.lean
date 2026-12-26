import VertexDecision.UniversalStationTimeFit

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


def recipe : Recipe := TileTime.combine hinge check rack

theorem stationT : TileTime.Polynomial recipe := jointT hinge_time check_time rack_time

theorem station_ok : TileTime.Correct recipe := joint hinge_ok check_ok rack_ok

theorem assemblyT : Fast id fun x => (TileTime.product recipe x).output :=
  productT stationT

theorem assembly_ok (x : Word) : (TileTime.product recipe x).agrees (Manufacture.assembly x) :=
  product_eq station_ok x

theorem machine :
    ∃ (M : Machine) (d j : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound d j x.length ∧ runInput M t x = some (true,tape) ∧
      tape.output = (TileTime.product recipe x).output ∧
      (TileTime.product recipe x).agrees (Manufacture.assembly x) :=
  jointMachine hinge_time check_time rack_time hinge_ok check_ok rack_ok

end VertexDecision.Universal.StationTime
