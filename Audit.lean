import Results
import Lean.Util.FoldConsts

set_option maxHeartbeats 85000000 in
open Lean in
run_cmd do
  let env ← getEnv
  let mut pending : List Name := []
  let mut localCount : Nat := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    if [`Bloom, `Blooming, `Bridge, `Flare, `IntegerFamily, `Results, `SingleCut, `ValidAlternative, `ValidCriterion, `ValidEnumerate, `ValidExpose, `ValidForms, `ValidGate, `ValidGeometry, `ValidGraph, `ValidInput, `ValidLine, `ValidLinks, `ValidMachine, `ValidMass, `ValidPlanes, `ValidProjection, `ValidRows, `ValidSeparate, `ValidSphere, `VertexCanonical, `VertexDecision, `VertexDecode, `VertexMachine].any (·.isPrefixOf m) then
      for x in md.constNames do
        if let some (.thmInfo _) := env.find? x then
          localCount := localCount + 1
          pending := x :: pending
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  while !pending.isEmpty do
    let x := pending.head!
    pending := pending.tail
    if seen.contains x then continue
    seen := seen.insert x
    if let some decl := env.find? x then
      if let .axiomInfo _ := decl then
        axioms := axioms.insert x
        unless [`propext, `Classical.choice, `Quot.sound].contains x do
          throwError "Unapproved axiom {x}"
      for d in decl.getUsedConstantsAsSet do
        if !seen.contains d then pending := d :: pending
    else throwError "Missing declaration {x}"
  logInfo m!"Checked {localCount} theorem declarations and {seen.size} dependencies. Axioms {axioms.toList}"

#print axioms VertexUnfolding.linear_lower_bound_with_reflections_and_crossings
#print axioms VertexUnfolding.input_checks
#print axioms VertexUnfolding.vertex_unfolding_all_64_variants
#print axioms VertexUnfolding.same_reduction
#print axioms VertexMachine.Universal.same_machine
#print axioms VertexMachine.Universal.normalize
#print axioms VertexMachine.Universal.catalogue
