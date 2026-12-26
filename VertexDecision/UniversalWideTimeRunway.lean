import VertexDecision.UniversalWideTimeLanding

namespace VertexDecision.Universal.WideTime
open Lean StripBuild
def inheritDecl (tag : Lean.Name) (fuel : Nat) (n : Lean.Name) : M Unit := do
  match fuel with
  | 0 => throwError "Exceeded depth at {n}"
  | k+1 =>
    if !original n || (← get).seen.contains n || (← get).table.contains n then return
    if (← getEnv).contains (renamed tag n) then
      bindNames tag [n]
      return
    remember n
    let info ← getConstInfo n
    let visit (q : Expr) := q.getUsedConstants.forM (inheritDecl tag k)
    visit info.type
    match info with
    | .thmInfo v => visit v.value
    | .defnInfo v => visit v.value
    | .ctorInfo v => inheritDecl tag k v.induct
    | .recInfo v => for a in v.all do inheritDecl tag k a
    | .inductInfo v => for a in v.ctors do inheritDecl tag k a
    | _ => pure ()

def clothe (tag n : Lean.Name) : M Unit := do
  inheritDecl tag 500 n
  modify fun s => {s with seen := {}}
  replay tag 500 n

set_option maxHeartbeats 7500000 in
run_cmd
  Lean.Elab.Command.liftCoreM <| do
    let _ ← (clothe `VertexDecision.Universal.Redrawn ``Scan.land_roof).run {table := Std.HashMap.ofList edits}

end VertexDecision.Universal.WideTime
