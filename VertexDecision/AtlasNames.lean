import VertexDecision.AtlasEnds

namespace VertexDecision.Trace.Build.Atlas
open Scan VertexDecision.Array

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 180000
set_option Elab.async false

variable {n m : ℕ} (Q : Fin m → Equation (Fin n))
local notation "U" => Skeleton.Panels (boards Q)
local notation "E" => Skeleton.Arm (boards Q)
local notation "R" => Kit.Flag (printKit Q)
section
open scoped Classical
noncomputable abbrev standardPanel : DecidableEq U := inferInstance
noncomputable abbrev standardArm : DecidableEq E := inferInstance

noncomputable abbrev finPanel : Fintype U := inferInstance
noncomputable abbrev finArm : Fintype E := inferInstance

theorem first_route (u : U) :
    ident Q u = (@Listing.names U (finPanel Q) (standardPanel Q) (panelList Q) u).val := rfl
theorem second_route : armId Q = @Listing.names E (finArm Q) (standardArm Q) (armList Q) := rfl
end

local instance panelEquality : DecidableEq U := panelDec Q
local instance armEquality : DecidableEq E := armDec Q

def people (d : Tokens) := @index U (panelEquality Q) (rawPanels Q d)
def hinges (d : Tokens) := @index E (armEquality Q) (rawArms Q d)

def owners (d : Tokens) (q : U) := (people Q d).order.idxOf q
def roster (d : Tokens) :=
  (people Q d).rows.map fun r => (r.2,typeId Q d r.1)

def flagCodes {T : Type} (d : Tokens) (b : Book M T) :=
  (roster Q d).flatMap fun p => (b.corners p.2).map (p.1,·)

def points {T : Type} [DecidableEq T] (d : Tokens) (b : Book M T) := index (flagCodes Q d b)

variable (d : Tokens)

theorem listing_same {X : Type} [Fintype X] [eq : DecidableEq X]
    (l : Listing X) (e : DecidableEq X) :
    (@index X eq l.data).rows = l.data.map (fun x => (x,(@Listing.names X _ e l x).val)) ∧
    (@index X eq l.data).order = order (@Listing.names X _ e l) := by
  rw [Subsingleton.elim e eq]
  clear e
  rw [label_order,index_rows,lookup_order]
  exact ⟨rfl,rfl⟩

open scoped Classical

theorem numbered_panels :
    (people Q d).rows = (panelList Q).data.map fun u => (u,ident Q u) := by
  rw [people,rawPanels_eq]
  simp only [first_route]
  exact (@listing_same U (finPanel Q) (panelEquality Q) (panelList Q) (standardPanel Q)).1

theorem numbered_arms :
    (hinges Q d).rows = (armList Q).data.map (fun e => (e,(armId Q e).val)) ∧
    (hinges Q d).order = order (armId Q) := by
  rw [hinges,rawArms_eq]
  rw [second_route]
  exact @listing_same E (finArm Q) (armEquality Q) (armList Q) (standardArm Q)

theorem owner_ok (u : U) : owners Q d u = ident Q u := by
  have h : (u,ident Q u) ∈ (people Q d).rows := by
    rw [numbered_panels]
    exact List.mem_map.mpr ⟨u,(panelList Q).all _,rfl⟩
  rw [people,index_rows,List.mem_map] at h
  obtain ⟨x,_,e⟩ := h
  obtain ⟨rfl,t⟩ := Prod.mk.inj e
  rw [owners,people,lookup_order]
  exact t

theorem roster_ok : roster Q d = (graph Q).roster := by
  rw [roster,numbered_panels,List.map_map]
  unfold graph
  exact List.map_congr_left (fun u _ => Prod.ext rfl (typeId_eq Q d u))

end VertexDecision.Trace.Build.Atlas
