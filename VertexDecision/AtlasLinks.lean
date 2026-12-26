import VertexDecision.AtlasTime

namespace VertexDecision.Trace.Build.Atlas
open Scan

structure Link (I : Type) where
  owner : ℕ
  model : I
  socket : Flag

structure Graph (I : Type) where
  root : ℕ
  roster : List (ℕ × I)
  links : List (Link I × Link I)

variable {I J : Type}

structure Glue (I J : Type) where
  seed : J
  stamp : I → Flag → J

def connect (c : Glue I J) (x y : Link I) : Arc ℕ (J × J) :=
  ⟨x.owner,y.owner,c.stamp y.model y.socket,c.stamp x.model x.socket⟩

def launch (b : Book I J) (c : Glue I J) (g : Graph I) : Output J × ℕ :=
  let arcs := g.links.flatMap (fun z => [connect c z.1 z.2,connect c z.2 z.1])
  let a : Input I J := ⟨g.root,c.seed,g.roster,arcs,g.links.length+1⟩
  let t := build b a
  (t.1,t.2 + g.links.length*8 + 1)

end VertexDecision.Trace.Build.Atlas

noncomputable section
namespace VertexDecision.Trace.Build.Atlas
open Flare Cap Tilt Lock VertexDecision.Array Scan
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option Elab.async false

attribute [local instance] Library.lab Library.test Library.rods

variable {m n : ℕ} (Q : Fin m → Equation (Fin n))
local notation "A" => printKit Q
local notation "U" => Skeleton.Panels (boards Q)
local notation "R" => Kit.Flag (printKit Q)

local notation "startPt" => westAnchor Q fixed_tiny
local notation "es" => order (armId Q)


def atSocket (i : Library.Model) (s : Flag) : V2 := match i with
  | none => 0
  | some x => (Library.kind (fixedS^4) x).atFlag fixedS s

def west : Library.Token := token (fun i : Fin 0 => Fin.elim0 i : Fin 0 → Equation (Fin 0))
  (westAnchor _ fixed_tiny)

def reference (p : V2) : J := if h : p ∈ Library.samples then code ⟨p,h⟩ else code west

def glue : Glue M J where
  seed := code west
  stamp m s := reference (atSocket (shape.symm m) s)

local notation "E" => Skeleton.Arm (boards Q)

def socketAt : E ⊕ E → Flag
  | .inl (.inl i) => ((boards Q).socket (.inl i)).flag
  | .inr (.inl i) => ((boards Q).socket (.inr i)).flag
  | .inl (.inr t) => markAt t
  | .inr (.inr _) => .tip

def heads (x : E ⊕ E) : Link M :=
  let owner := (A).graph.endAt x
  ⟨ident Q owner,label Q owner,socketAt Q x⟩

def graph : Graph M where
  root := ident Q (startPt).1
  roster := (panelList Q).data.map fun u => (ident Q u,label Q u)
  links := (es).map fun i => (heads Q (.inl i),heads Q (.inr i))


theorem socket_point (i : E ⊕ E) :
    atSocket (model Q ((A).graph.endAt i)) (socketAt Q i) = (token Q ((A).pin i)).val := by
  rcases i with (i|t)|(i|t)
  · change atSocket (some (coded Q ((boards Q).graph.left i))) _ = _
    rw [atSocket,coded_ok]
    rfl
  · change atSocket (some (coded Q t.val.1)) _ = _
    rw [atSocket,coded_ok]
    rfl
  · change atSocket (some (coded Q ((boards Q).graph.right i))) _ = _
    rw [atSocket,coded_ok]
    rfl
  · rfl

theorem stamp_eq (i : E ⊕ E) :
    glue.stamp (heads Q i).model (heads Q i).socket = key Q ((A).pin i) := by
  dsimp only [glue,heads,label]
  rw [shape.symm_apply_apply,socket_point,reference,dite_eq_left (token Q ((A).pin i)).property]
  rfl

theorem joined (l : List E) :
    ((l.map fun i => (heads Q (.inl i),heads Q (.inr i))).flatMap
      fun z => [connect glue z.1 z.2,connect glue z.2 z.1]) =
    (pins (A).pins.graph (A).pins.pin l).map (rekey (ident Q) (pair Q)) := by
  unfold Scan.pins
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.flatMap_cons,ih,List.flatMap_cons,List.map_append]
    refine congrArg (· ++ _) ?_
    dsimp only [connect]
    rw [stamp_eq,stamp_eq]
    rfl

theorem launch_eq :
    launch atlas glue (graph Q) = ((build atlas (source Q)).1,
      (build atlas (source Q)).2 + (es).length*8 + 1) := by
  dsimp only [launch,graph]
  rw [joined,List.length_map]
  rfl

end VertexDecision.Trace.Build.Atlas
