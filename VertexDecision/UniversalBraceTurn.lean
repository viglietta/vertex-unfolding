import VertexDecision.UniversalBraceAxes

noncomputable section
namespace VertexDecision.Universal.Brace
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Bar.Node
open VertexDecision.Universal.Wire (Sheet route)
open VertexDecision.Universal.Lattice (unit)
open Fabric (view course course_step)
open Fabric.Tines (rack rackPoint)
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {up : Bool} {i j : Bar.Node} {x c : XY} {L : ℚ}

namespace Job
variable (a : Job Q) {k : Sheet u h Q}

def rail (h : 0 < u) (up : Bool) : Distance.Rail u h Q := .inr (.inr (a.lead h up))

theorem lead_step (h : 0 < u) (up : Bool) :
    Regular.other (a.rail h up) true - Regular.socket (a.rail h up) true = head up .stem := by
  let p := Wire.onTap (a.lead h up)
  have k := p.oriented
  have r : p.kind = .bar := by cases up <;> rfl
  rw [r] at k
  change poleAt p.port = (if p.left then Pole.bottom else Pole.top) at k
  change Wire.atPort p.port (Wire.way p.kind p.left (Wire.last p.kind _).val) -
    Wire.atPort p.port (Wire.goal p.kind _) = _
  rw [Wire.outer,Wire.delta,k]
  cases up <;> rfl

theorem lead_view (h : 0 < u) (up flip : Bool) :
    axes h (Regular.edge (a.rail h up)) (Regular.active (a.rail h up)) flip (a.pin u up .stem) =
      Regular.pose (axis (head up .stem)) (!flip) := by
  have a1 : realPt (Regular.other (a.rail h up) true - Regular.socket (a.rail h up) true) =
      Regular.axis (axis (head up .stem)) := by
    rw [a.lead_step,axis_ok (head_step up .stem)]
  have a2 : a.pin u up .stem = Distance.Rail.tip (a.rail h up) true := (a.landing h up).symm
  rw [a2,show (!flip) = (flip ^^ true) by cases flip <;> rfl]
  exact Regular.setting _ _ _ a1

theorem front_view (h : 0 < u) (up flip : Bool) (i : Bar.Node)
    (p : Decor.active (a.incoming h up i) = true) :
    axes h _ p flip (a.pin u up i) = Regular.pose (axis (head up i)) (!flip) := by
  by_cases v : i = .stem
  · subst i
    exact a.lead_view h up flip
  have k : a.incoming h up i = a.tile h up (Bar.parent i) := by rw [incoming,ite_eq_right v]
  generalize a.incoming h up i = z at p k ⊢
  subst z
  rw [a.in_axes h up flip i v]
  have t : Fabric.hand true (Fabric.shaft 0 (course up (Bar.parent i))) =
      Regular.axis (axis (head up i)) := by
    rw [← axis_ok (head_step up i)]
    ext <;> simp [head,Fabric.hand,Fabric.shaft,realPt]
  rw [Regular.swing _ _ _ _ t]
  cases flip <;> rfl

theorem back_view (h : 0 < u) (up flip : Bool) (i : Bar.Node)
    (p : Decor.active (a.tile h up (after i)) = true) :
    axes h _ p flip (a.pin u up (after i)) = Regular.pose (axis (foot up i)) flip := by
  rw [a.out_axes]
  have t : Fabric.hand false (Fabric.shaft 0 (course up (after i))) =
      Regular.axis (axis (foot up i)) := by
    rw [foot,← axis_ok (course_step up (after i))]
    simp [Fabric.hand,Fabric.shaft]
  rw [Regular.swing _ _ _ _ t]
  cases flip <;> rfl

end Job

end VertexDecision.Universal.Brace

