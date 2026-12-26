import Lean.Replay
import Lean.Util.Path

open Lean

private def localModule (m : Name) : Bool :=
  [`Bloom, `Blooming, `Bridge, `Flare, `IntegerFamily,
   `Results, `SingleCut, `ValidAlternative, `ValidCriterion, `ValidEnumerate,
   `ValidExpose, `ValidForms, `ValidGate, `ValidGeometry, `ValidGraph,
   `ValidInput, `ValidLine, `ValidLinks, `ValidMachine, `ValidMass,
   `ValidPlanes, `ValidProjection, `ValidRows, `ValidSeparate, `ValidSphere,
   `VertexCanonical, `VertexDecision, `VertexDecode, `VertexMachine].any (·.isPrefixOf m)

private def readParts (m : Name) : IO (ModuleData × ModuleData) := do
  let main ← findOLean m
  let mut files := #[main]
  for l in [OLeanLevel.server, OLeanLevel.private] do
    let f := l.adjustFileName main
    if ← f.pathExists then files := files.push f
  let parts ← readModuleDataParts files
  let some (first, _) := parts[0]? | throw <| IO.userError s!"No data in {m}"
  let some (last, _) := parts.back? | throw <| IO.userError s!"No constants in {m}"
  return (first, last)

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let result ← IO.Process.run {
    cmd := "lake", args := #["query", "+Results:transImports"]
    env := #[("LEAN_NUM_THREADS", some "1")] }
  let names := (result.splitOn "\n").toArray.map fun s => s.trimAscii.toString.toName
  let modules := (names.filter localModule).push `Results
  unless modules.size == 2332 do
    throw <| IO.userError s!"Expected 2332 project modules, found {modules.size}"
  let mut imports := #[]
  let mut data := #[]
  let mut seen : NameSet := {}
  for m in modules do
    unless localModule m && !seen.contains m do
      throw <| IO.userError s!"Unexpected or duplicate module {m}"
    let (header, md) ← readParts m
    for i in header.imports do
      if localModule i.module then
        unless seen.contains i.module do
          throw <| IO.userError s!"{m} precedes its import {i.module}"
      else if !imports.contains i then
        imports := imports.push i
    seen := seen.insert m
    data := data.push (m, md)
  let base ← importModules imports {} 0
  for m in base.header.moduleNames do
    if localModule m then throw <| IO.userError s!"Project module in base: {m}"
  let mut kernel := base.toKernelEnv
  let mut checked := 0
  for (m, md) in data do
    let mut decls : Std.HashMap Name ConstantInfo := {}
    for ci in md.constants do decls := decls.insert ci.name ci
    kernel ← kernel.replay decls
    for ci in md.constants do
      if let .thmInfo orig := ci then
        let some (.thmInfo thm) := kernel.find? ci.name
          | throw <| IO.userError s!"Missing theorem {ci.name}"
        unless thm.type == orig.type do throw <| IO.userError s!"Changed theorem {ci.name}"
        checked := checked + 1
    IO.println s!"replayed {m}"
    if checked % 100 < 10 then (← IO.getStdout).flush
  IO.println s!"Kernel replay checked {checked} theorems."
