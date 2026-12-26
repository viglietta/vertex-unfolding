import Lean.AddDecl
import Lean.Util.FoldConsts
import Lean.Elab.Command

namespace VertexDecision.StripBuild
open Lean

abbrev Table := Std.HashMap Name Name

structure State where
  seen : NameSet := {}
  table : Table := {}

def renamed (tag n : Name) := tag ++ n.replacePrefix `VertexDecision .anonymous

def retarget (tab : Table) (e : Expr) : Expr :=
  let rec go (fuel : Nat) (q : Expr) : Expr :=
    match fuel with
    | 0 => q
    | k+1 => q.replace fun t => match t with
      | .const n ls => (tab[n]?).map fun b => Expr.const b ls
      | .proj n i z => (tab[n]?).map fun b => Expr.proj b i (go k z)
      | _ => none
  go 48 e

abbrev M := StateT State CoreM

def bindNames (tag : Name) (names : List Name) : M Unit :=
  modify fun s => { s with table := names.foldl (fun a b => a.insert b (renamed tag b)) s.table }

def remember (n : Name) : M Unit :=
  modify fun s => { s with seen := s.seen.insert n }

def original (n : Name) : Bool :=
  (`VertexDecision).isPrefixOf n || (`_private.VertexDecision).isPrefixOf n

def replay (tag : Name) (fuel : Nat) (n : Name) : M Unit := do
  match fuel with
  | 0 => throwError "Exceeded depth at {n}"
  | k+1 =>
    if !original n || (← get).seen.contains n || (← get).table.contains n then return
    remember n
    let info ← getConstInfo n
    let visit (q : Expr) : M Bool := do
      let cs := q.getUsedConstants
      for a in cs do
        if original a then replay tag k a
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
    | .ctorInfo v => replay tag k v.induct
    | .recInfo v => for a in v.all do replay tag k a
    | .inductInfo v =>
      let mut changed ← visit v.type
      let mut ctors := []
      for a in v.ctors do
        let c ← getConstInfo a
        if ← visit c.type then changed := true
        ctors := (a,c.type) :: ctors
      if changed then
        unless v.all == [n] && !v.isRec do throwError "Unsupported inductive {n}"
        bindNames tag (n :: (n ++ `rec) :: v.ctors)
        let tab := (← get).table
        let ind : InductiveType := { name := renamed tag n, type := retarget tab v.type, ctors := ctors.reverse.map fun (a,t) => {name := renamed tag a, type := retarget tab t} }
        addDecl (.inductDecl v.levelParams v.numParams [ind] false)
    | _ => pure ()

def build (basis : List (Name × Name)) (targets : List Name) (tag : Name := `VertexDecision.StripBuild) : CoreM Unit := do
  let _ ← (targets.forM (replay tag 500)).run {table := Std.HashMap.ofList basis}

end VertexDecision.StripBuild
