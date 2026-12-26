import VertexDecision.StripBuildBase

namespace VertexDecision.Universal.WideTime.Refresh
open Lean StripBuild

def machine (n : Name) : Bool :=
  (`VertexMachine).isPrefixOf n || (`_private.VertexMachine).isPrefixOf n

def pass (tag : Name) (fuel : Nat) (n : Name) : M Unit := do
  match fuel with
  | 0 => throwError "Exceeded depth at {n}"
  | k+1 =>
    if original n then
      replay tag 500 n
      return
    if !machine n || (← get).seen.contains n || (← get).table.contains n then return
    remember n
    let info ← getConstInfo n
    let visit (q : Expr) : M Bool := do
      let cs := q.getUsedConstants
      for a in cs do
        if original a || machine a then pass tag k a
      let tab := (← get).table
      return cs.any tab.contains
    match info with
    | .thmInfo v =>
      if ← visit v.type then
        let _ ← visit v.value
        let tab := (← get).table
        let name := renamed tag n
        let decl := Declaration.thmDecl { v with name, all := [name], type := retarget tab v.type, value := retarget tab v.value }
        addDecl decl
        bindNames tag [n]
    | .defnInfo v =>
      let t ← visit v.type
      let p ← visit v.value
      if t || p then
        let tab := (← get).table
        let name := renamed tag n
        let decl := Declaration.defnDecl { v with name, all := [name], type := retarget tab v.type, value := retarget tab v.value, safety := .safe }
        addDecl decl
        bindNames tag [n]
    | _ => pure ()

end VertexDecision.Universal.WideTime.Refresh
