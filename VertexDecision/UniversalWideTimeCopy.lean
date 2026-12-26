import VertexDecision.UniversalWideTimeRaw
import VertexDecision.UniversalWideTimeReplay

namespace VertexDecision.Universal.WideTime
open Lean VertexMachine.Param Cap.Pins
def edits : List (Lean.Name × Lean.Name) := StripBuild.initial ++ [
    (``Cap.Plates.special,``Cap.Plates.faceLabel),
    (``Scan.special,``sidePort),
    (``PinsTime.specialT,``portT),
    (``PricedData,``RawData),
    (``PricedData.size,``RawData.size),
    (``PricedData.original,``RawData.original),
    (``PricedData.rotated,``RawData.rotated),
    (``PricedData.width,``RawData.width),
    (``PricedData.normal,``RawData.normal),
    (``PricedData.upright,``RawData.upright),
    (``PricedData.wide,``RawData.wide),
    (``PricedData.same,``RawData.same),
    (``PricedData.extract,``RawData.extract),
    (``PricedData.provide,``RawData.provide),
    (``Scan.base,``stripBase),
    (``Scan.wall,``stripWall),
    (``Scan.mate,``stripMate),
    (``Scan.base_eq,``stripBase_eq),
    (``Scan.wall_eq,``stripWall_eq),
    (``Scan.mate_eq,``stripMate_eq),
    (``PinsTime.baseT,``stripBaseT),
    (``PinsTime.wallT,``stripWallT),
    (``PinsTime.mateT,``stripMateT)]

def bothPasses (xs : List Lean.Name) : StripBuild.M Unit := do
  let tag := `VertexDecision.Universal.Redrawn
  Refresh.pass tag 500 ``RawRun
  Refresh.pass tag 500 ``Parameters.Executed.raw_ready
  modify fun s => {s with table :=
    (s.table.insert ``ReadyRun (StripBuild.renamed tag ``RawRun)).insert ``Parameters.Executed.ready (StripBuild.renamed tag ``Parameters.Executed.raw_ready)}
  xs.forM (Refresh.pass tag 500)

set_option maxHeartbeats 12500000 in
run_cmd
  Lean.Elab.Command.liftCoreM <| do
    let _ ← (bothPasses [
    ``Scan.printed,
    ``Scan.layout_ok,
    ``Scan.records_listed,
    ``PinsTime.dataT,
    ``PinsTime.paintedRoofT,
    ``PinsTime.marksT,
    ``PinsTime.routesT,
    ``PinsTime.cellsT,
    ``PinsTime.fabricateT]).run {table := Std.HashMap.ofList edits}

end VertexDecision.Universal.WideTime
