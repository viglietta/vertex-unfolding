import VertexDecision.UniversalPhysicalCheckReach
import VertexDecision.UniversalMeasure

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

def offset (D : Design Q (rate u)) (j : Job Q) (up : Bool) :=
  if up then D.pos j.slot.right else D.pos j.slot.left

def mark (D : Design Q (rate u)) (j : Job Q) (up : Bool) (i : Bar.Node) :=
  offset D j up + read u (j.pin u up i)

theorem pin_read (h : 0 < u) (j : Job Q) (up : Bool) (i : Bar.Node) :
    read u (j.pin u up i) = read u (j.hub u up) +
      (1/10000000:ℝ) • realPt (SocketBlock.post up i) := by
  have p : (0:ℝ) < u := by exact_mod_cast h
  ext <;> simp [Job.pin,Brace.atPin,Fabric.Tines.rackPoint,Lattice.read,Bar.point,Bar.scale,
    Lattice.unit_eq,realPt] <;> field_simp <;> ring

def site (D : Design Q (rate u)) (j : Job Q) (up b : Bool) (i : Fin 18) :=
  mark D j up (.arm b i)

theorem span (h : 0 < u) (D : Design Q (rate u)) (j : Job Q) (up b : Bool) :
    Plane.det (site D j up b 13 - site D j up b 12)
      (site D j up b 14 - site D j up b 13) ≠ 0 := by
  simp only [site,mark,pin_read h,add_sub_add_left_eq_sub]
  cases up <;> cases b <;> norm_num [Plane.det,realPt,SocketBlock.post,
    Bar.upside,Bar.joint,Bar.hand,Bar.line]

def bend (h : 0 < u) (D : Design Q (rate u)) (j : Job Q) (up b : Bool) : Arm :=
  ⟨site D j up b 12,site D j up b 13 - site D j up b 12,
   site D j up b 14 - site D j up b 13,(Lock.Plate.hand b,0),span h D j up b⟩

theorem mid (h : 0 < u) (D : Design Q (rate u)) (j : Job Q) (up b : Bool) :
    (bend h D j up b).mid = site D j up b 13 := by simp [Arm.mid,bend]

theorem tip (h : 0 < u) (D : Design Q (rate u)) (j : Job Q) (up b : Bool) :
    (bend h D j up b).tip = site D j up b 14 := by
  rw [Arm.tip,mid]
  simp [bend]

end VertexDecision.Universal.Drive
