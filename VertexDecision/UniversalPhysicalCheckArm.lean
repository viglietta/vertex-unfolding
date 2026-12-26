import VertexDecision.UniversalPhysicalCheckGap

noncomputable section
namespace VertexDecision.Universal.PhysicalCheck
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (rate read unit)
open Ten Ten.Contact Ten.End
open Ten.World (Pose)
open PhysicalHinge (cycle occurs ten shift shift_view Direct shift_direct)
open UniversalWrite (Spread)

variable {d δ s j k ε : ℝ} {p q v w : V2} {u : ℤ} {z : Slot} {i : Fin 8}
    {t : Build.Test} {m n : ℕ} {Q : Fin m → Equation (Fin n)}

variable {D : Design Q (rate u)}
open UniversalWrite (Stage Arm)
open VertexDecision.Universal.Lattice (LeadsOf)
open scoped Classical

def dock (u : ℤ) (p : Port) (r : V2) (k : ℕ) :=
  r + read u (Trunk.post u (Wire.atPort p (Wire.sweep k)) (Wire.atPort p (Wire.sweep (k-1))))

def distal (u : ℤ) (p : Port) (r : V2) :=
  r + read u (Wire.landing u p .compare false)

set_option maxHeartbeats 650000 in
theorem span (hu : 0 < u) (p : Port) (r : V2) :
    Plane.det (dock u p r 47 - dock u p r 46) (distal u p r - dock u p r 47) = 7/4 := by
  simp only [dock,distal,Wire.landing,Wire.goal,Wire.way,Wire.last,(Trunk.post_ok _ _ _).read_eq hu]
  norm_num [Wire.sweep]
  cases eq : poleAt p <;> norm_num [Wire.atPort,eq,east,Pole.ray,Trace.center,realPt,Plane.det] <;> ring

def arm (hu : 0 < u) (p : Port) (r v : V2) : Arm :=
  ⟨dock u p r 46,dock u p r 47 - dock u p r 46,distal u p r - dock u p r 47,v,
    by rw [span hu]; norm_num⟩

theorem middle (hu : 0 < u) (p : Port) (r v : V2) :
    (arm hu p r v).mid = dock u p r 47 := by
  simp [Arm.mid,arm]

theorem tip (hu : 0 < u) (p : Port) (r v : V2) :
    (arm hu p r v).tip = distal u p r := by
  rw [Arm.tip,middle]
  simp [arm]

def stage (hu : 0 < u) (D : Design Q (rate u)) (z : Slot) (i : Fin 8) (b : Bool) : Stage :=
  if b then .last (arm hu ⟨z,i,false⟩ (D.pos z.right) (inward z i)) else .fixed

theorem speed (hu : 0 < u) (D : Design Q (rate u)) (z : Slot) (i : Fin 8) (b : Bool) :
    Stage.Speed (stage hu D z i b) (if b then inward z i else 0) := by
  cases b
  · exact .fixed
  exact .endplate (arm hu ⟨z,i,false⟩ (D.pos z.right) (inward z i))

theorem apply_stage (hu : 0 < u) (D : Design Q (rate u)) (z : Slot) (i : Fin 8)
    (b : Bool) (ε : ℝ) (x : V2) :
    (stage hu D z i b).pose ε ((pose D z i 0 b).view x) = (pose D z i ε b).view x := by
  rw [(speed hu D z i b).motion]
  cases b <;> simp [pose,shift_view]
  abel

end VertexDecision.Universal.PhysicalCheck
