import VertexDecision.AtlasIndex

namespace VertexDecision.Trace.Build.Atlas
open Scan VertexDecision.Array

variable {n m : ℕ} (Q : Fin m → Equation (Fin n))

noncomputable def flagRule (r : Library.Model) (w : Pole) (b : Bool) : Prop :=
  match r with
  | none => False
  | some i =>
    let d := Library.kind (fixedS^4) i
    if b then d.owns w = true else d.bonded w = true

structure Tokens where
  translate : Library.Model → M
  needed : Library.Model → Pole → Bool → Bool
  translates : ∀ i, translate i = shape i
  agrees : ∀ i p b, needed i p b = true ↔ flagRule i p b

noncomputable def tokens : Tokens := by
  classical
  exact ⟨shape,fun i p b => decide (flagRule i p b),fun _ => rfl,fun _ _ _ => by simp⟩

local notation "U" => Skeleton.Panels (boards Q)
local notation "E" => Skeleton.Arm (boards Q)
local notation "D" => Skeleton.kind (boards Q)

def markTest (d : Tokens) (x : Main Q × Pole × Bool) :=
  d.needed (some (coded Q x.1)) x.2.1 x.2.2

theorem markTest_iff (d : Tokens) (x : Main Q × Pole × Bool) :
    markTest Q d x ↔ if x.2.2 then (D x.1).owns x.2.1 = true
      else (D x.1).bonded x.2.1 = true := by
  rw [markTest,d.agrees,flagRule,coded_ok]
  rfl

def tags (d : Tokens) : List (Tags D) :=
  ((pieces Q).prod (poles.prod Listing.bool)).data.filterMap fun x =>
    if h : markTest Q d x then some ⟨x,(markTest_iff Q d x).mp h⟩ else none

def rawPanels (d : Tokens) : List U :=
  (pieces Q).data.map Sum.inl ++ (tags Q d).map Sum.inr

def rawArms (d : Tokens) : List E :=
  (edges Q).data.map Sum.inl ++ (tags Q d).map Sum.inr

theorem tags_eq (d : Tokens) : tags Q d = (marks Q).data := by
  unfold tags marks labelsAt Listing.filter
  apply List.filterMap_congr
  · rfl
  intro x _
  split
  · rename_i h
    rw [dite_eq_left ((markTest_iff Q d x).mp h)]
  · rename_i h
    rw [dite_eq_right (mt (markTest_iff Q d x).mpr h)]

theorem rawPanels_eq (d : Tokens) : rawPanels Q d = (panelList Q).data := by
  rw [rawPanels,tags_eq]
  rfl

theorem rawArms_eq (d : Tokens) : rawArms Q d = (armList Q).data := by
  rw [rawArms,tags_eq]
  rfl

def typeId (d : Tokens) : U → M
  | .inl i => d.translate (some (coded Q i))
  | .inr _ => d.translate none

theorem typeId_eq (d : Tokens) (i : U) : typeId Q d i = label Q i := by
  cases i <;> rw [typeId,d.translates] <;> rfl

local instance decTap : DecidableEq (Tap Q) :=
  fun x y => decidable_of_iff (x.port = y.port) Tap.unique.eq_iff

set_option synthInstance.maxSize 16384
local instance gridDec (k : ℕ) : DecidableEq (GridPieces k) := inferInstance
local instance latticeDec (k : ℕ) : DecidableEq (LatticeEdges k) := inferInstance
local instance twigDec : DecidableEq (Twigs Q) := inferInstance
local instance mainDec : DecidableEq (Main Q) := inferInstance
local instance edgeDec : DecidableEq (Edges Q) := inferInstance
local instance tagDec : DecidableEq (Tags D) := inferInstance
def panelDec : DecidableEq U := inferInstance
def armDec : DecidableEq E := inferInstance

end VertexDecision.Trace.Build.Atlas
