import VertexDecision.UniversalDriveRack
import VertexDecision.UniversalPhysicalCheckLead

noncomputable section
namespace VertexDecision.Universal.Drive
open Flare Trace Trace.Build UniversalWrite
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (read rate)
open Brace (Job)
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {up b : Bool} {D : Design Q (rate u)} {j : Job Q} {L : ℚ}

open VertexDecision.Universal.Lattice (Address Parts StationPart blockAt LeadsOf endpiece)
open Wire (route Sheet)
open PhysicalCheck (wireStage)

def task (h : 0 < u) (D : Design Q (rate u)) (a : Address Q) : StationPart a → Stage := by
  rcases a with ⟨⟨⟨z,i,b⟩,d,f,c⟩,w⟩
  cases d with
  | hinge => exact fun _ => .fixed
  | check t => exact PhysicalCheck.stage h D z i
  | bar long => exact drive h D ⟨z,i,long,f,c⟩

def phaseAt (h : 0 < u) (D : Design Q (rate u)) : Sheet u h Q → Stage :=
  Sum.elim (wireStage h D) (fun i => task h D i.1 i.2)

theorem incoming (h : 0 < u) (D : Design Q (rate u)) (l : LeadsOf u h Q) :
    Stage.Joint (task h D l.1 (endpiece l).2)
      (wireStage h D ((route u h Q).base l))
      (D.pos (Lattice.owner l) + read u ((route u h Q).site l)) := by
  rcases l with ⟨⟨⟨⟨z,i,b⟩,d,f,c⟩,w⟩,r⟩
  change b = true at w
  subst b
  change z.used (n+3*m) at f
  change Build.code Q z i = some d at c
  cases d with
  | hinge =>
    rcases r with k|k <;> simp [Wire.route,Wire.tail,wireStage,PhysicalCheck.moving,Wire.onTap,Tap.kind,Tap.peer,Build.Device.kind] <;> exact .same .fixed _
  | bar long =>
    rcases r with k|k <;>
      obtain rfl : k = (0:Fin 1) := Subsingleton.elim (α:=Fin 1) _ _ <;>
      simp only [Wire.route,Wire.tail,wireStage] <;>
      rw [ite_eq_right (by rintro ⟨t,_⟩; exact (by decide : RodKind.bar ≠ .compare) t)] <;>
      exact .same .fixed _
  | check t =>
    rcases r with k|k
    · obtain rfl : k = (0:Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
      exact PhysicalCheck.lead_joint (l:=⟨Lattice.address f c,.inl (0:Fin 1)⟩) (hu:=h) D
        (t:=t) rfl
    obtain rfl : k = (0:Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
    exact PhysicalCheck.lead_joint (l:=⟨Lattice.address f c,.inr (0:Fin 1)⟩) (hu:=h) D
      (t:=t) rfl

end VertexDecision.Universal.Drive
