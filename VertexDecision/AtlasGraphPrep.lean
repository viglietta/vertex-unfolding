import VertexDecision.AtlasNames

namespace VertexDecision.Trace.Build.Atlas
open Scan VertexDecision.Array
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 200000
set_option Elab.async false
variable {n m : ℕ} (Q : Fin m → Equation (Fin n)) (d : Tokens)
local notation "U" => Skeleton.Panels (boards Q)
local notation "E" => Skeleton.Arm (boards Q)
local notation "D" => Skeleton.kind (boards Q)

def headAt (i : U) (s : Flag) : Link M := ⟨owners Q d i,typeId Q d i,s⟩

def cable : E → Link M × Link M
  | .inl e => (headAt Q d (.inl (left Q e)) (first Q e).flag,
               headAt Q d (.inl (right Q e)) (last Q e).flag)
  | .inr t => (headAt Q d (.inl t.val.1)
    (if t.val.2.2 then .long t.val.2.1 else .short t.val.2.1),headAt Q d (.inr t) .tip)

def prepare : Graph M where
  root := owners Q d (.inl (.inl (westAt (n+3*m))))
  roster := roster Q d
  links := (hinges Q d).order.map (cable Q d)

theorem cable_eq (e : E) :
    cable Q d e = (heads Q (.inl e),heads Q (.inr e)) := by
  cases e with
  | inl i =>
    dsimp only [cable,headAt]
    rw [left_eq,right_eq,first_eq,last_eq,owner_ok,owner_ok,typeId_eq,typeId_eq]
    rfl
  | inr t =>
    dsimp only [cable,headAt]
    rw [owner_ok,owner_ok,typeId_eq,typeId_eq]
    rfl

theorem prepare_eq : prepare Q d = graph Q := by
  unfold prepare
  rw [owner_ok,roster_ok,(numbered_arms Q d).2]
  rw [show cable Q d = _ from funext (cable_eq Q d)]
  rfl

end VertexDecision.Trace.Build.Atlas
