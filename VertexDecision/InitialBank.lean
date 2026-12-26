import VertexDecision.RimHeight
import VertexDecision.BankRows

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Patch Separation Slice Filter _root_.Topology
open scoped Classical

variable {U K R : Type} {A : Pins U K R} [Fintype R] (D : A.Parameters)
variable (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
variable {j : A.Tile} {sel : Nonroot j → Fin 3} (S : A.Design sel)

theorem reference_hub (t : A.Tile) (i : Fin 3) :
    D.reference X pos S 0 0 0 0 (.inl (interior t)) i = S.center t := by
  change xy (D.platform X pos (fun _ => 1) S 0 0 0 0 (Cap.H (i,t))) = _
  rw [platform,D.peak_hub]
  simp [xy,realize,centers,mini,minusCopy]

theorem reference_slot (b : Bool) (p : A.WallIndex) (i : Fin 3) :
    D.reference X pos S 0 0 0 0 (bankSlot b p) i = D.low X pos 0 (shaft A b p) := by
  obtain ⟨_,h⟩ := D.slot_drift X pos S b p i
  simpa using h 0

theorem reference_mark (c : Ordinary A.WallIndex sel) (m : Row) (i : Fin 3) :
    D.reference X pos S 0 0 0 0 (.inr (m,c)) i =
      xy ((D.facePlan X pos (fun _ => 1) S 0 0 0 0 originLift c).mark m) := by
  rw [reference,realPoint,Blueprint.rim_zero]

theorem reference_zero (a : A.Bank sel) (i : Fin 3) :
    D.reference X pos S 0 0 0 0 a i = D.focus X pos S a := by
  unfold focus
  rcases a with ((t|p)|p)|⟨m,c⟩
  · exact (D.reference_hub X pos S t i).trans (D.reference_hub X pos S t 0).symm
  · exact (D.reference_slot X pos S false p i).trans (D.reference_slot X pos S false p 0).symm
  · exact (D.reference_slot X pos S true p i).trans (D.reference_slot X pos S true p 0).symm
  rw [reference_mark,reference_mark]

def oldLoc (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3) (D : A.Parameters)
    (center : A.Tile → V2) : Old A.Tile A.WallIndex → V2
  | .inl (.inl t) => center t
  | .inl (.inr p) => D.low X pos 0 (shaft A false p)
  | .inr p => D.low X pos 0 (shaft A true p)

def collapsed (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3) (D : A.Parameters)
    (center : A.Tile → V2) : Corner (Belt R) A.Tile A.WallIndex → V2
  | .inl i => D.low X pos 0 i
  | .inr (_,j) => D.oldLoc X pos center j

theorem old_reference (z : Old A.Tile A.WallIndex) (i : Fin 3) :
    D.reference X pos S 0 0 0 0 (.inl z) i = D.oldLoc X pos S.center z := by
  rcases z with (t|p)|p
  · exact D.reference_hub X pos S t i
  · exact D.reference_slot X pos S false p i
  · exact D.reference_slot X pos S true p i

theorem collapsed_plan (a) :
    xy (D.platform X pos (fun _ => 1) S 0 0 0 0 a) = D.collapsed X pos S.center a := by
  rcases a with i|⟨k,z⟩
  · simp [platform,peakPos,xy,realize,placeAt,collapsed]
  exact D.old_reference X pos S z k

end VertexDecision.Cap.Pins.Parameters
