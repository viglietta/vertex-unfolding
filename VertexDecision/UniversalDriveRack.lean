import VertexDecision.UniversalDriveBend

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

def phase (A : Arm) (k : ℕ) : Stage :=
  if k < 12 then .fixed else if k = 12 then .first A else if k = 13 then .second A else .last A

def stage (h : 0 < u) (D : Design Q (rate u)) (j : Job Q) (up : Bool) : Bar.Node → Stage
  | .arm b i => if up || !b then phase (bend h D j up b) i.val else .fixed
  | _ => .fixed

theorem arm_joint (h : 0 < u) (D : Design Q (rate u)) (j : Job Q) (up b : Bool) (i : Fin 18) :
    Stage.Joint (stage h D j up (.arm b i)) (stage h D j up (Bar.parent (.arm b i)))
      (site D j up b i) := by
  by_cases e : i.val = 0
  · rw [Bar.parent,ite_eq_left e,stage]
    change Stage.Joint _ .fixed _
    simp only [phase,e,show 0 < 12 by decide,ite_true,ite_self]
    exact .same _ _
  rw [Bar.parent,ite_eq_right e,stage,stage]
  split
  · by_cases f : i = 12
    · subst i
      exact .start (bend h D j up b)
    by_cases g : i = 13
    · subst i
      rw [← mid h]
      exact .elbow (bend h D j up b)
    by_cases k : i = 14
    · subst i
      rw [← tip h]
      exact .finish (bend h D j up b)
    have t (A : Arm) : phase A i.val = phase A (i.val - 1) := by
      unfold phase
      split_ifs <;> first | rfl | omega
    rw [t]
    exact .same _ _
  exact .same _ _

theorem rack_joint (h : 0 < u) (D : Design Q (rate u)) (j : Job Q) (up : Bool) (i : Bar.Node) :
    Stage.Joint (stage h D j up i) (stage h D j up (Bar.parent i)) (mark D j up i) := by
  cases i with
  | arm b k => exact arm_joint h D j up b k
  | _ => exact .same .fixed _

def drive (h : 0 < u) (D : Design Q (rate u)) (j : Job Q) : SocketBlock.Piece → Stage
  | .rack up i => stage h D j up i
  | _ => .fixed

theorem moved (h : 0 < u) (D : Design Q (rate u)) (j : Job Q) (up b : Bool) (x : V2)
    (t : ℝ) :
    (stage h D j up (.arm b 17)).pose t x =
      x + (Lock.Plate.hand b * Measure.common t up b,0) := by
  simp only [stage,Measure.common]
  split
  · change x + t • ((Lock.Plate.hand b,0):V2) = _
    ext <;> simp [mul_comm]
  simp [Stage.pose,Stage.move,show ((0,0):V2) = 0 by rfl]

end VertexDecision.Universal.Drive
