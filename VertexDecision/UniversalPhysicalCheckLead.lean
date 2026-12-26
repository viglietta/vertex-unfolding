import VertexDecision.UniversalPhysicalCheckReach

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

variable {hu : 0 < u} {a : Tap Q} {l : LeadsOf u hu Q}

theorem side (D : Design Q s) (a : Tap Q) (x : V2) :
    (pose D a.port.slot a.port.num 0 (!a.left)).view x = D.pos a.port.owns + x := by
  cases c : a.port.left <;> simp [pose,Tap.left,Port.owns,c,shift_view,add_comm]

theorem endpoint (hu : 0 < u) (D : Design Q (rate u)) (e : a.dev = .check t) (key : Bool) :
    Stage.Joint (stage hu D a.port.slot a.port.num (!a.left))
      (if moving a then .second (motion hu D a) else .fixed)
      (D.pos a.port.owns + read u (Wire.landing u a.port a.kind key)) := by
  have eq : a.kind = .compare := by rw [Tap.kind,e]; rfl
  cases f : a.port.left
  · have n : moving a := ⟨eq,f⟩
    rw [ite_eq_left n,eq]
    have endEq : stage hu D a.port.slot a.port.num (!a.left) = .last (motion hu D a) := by
      simp [stage,motion,Tap.left,Port.owns,f,show Port.mk a.port.slot a.port.num false = a.port by rw [← f]]
    rw [endEq]
    change Stage.Joint _ _ (distal u a.port (D.pos a.port.owns))
    rw [← tip hu a.port (D.pos a.port.owns) (inward a.port.slot a.port.num)]
    exact .finish _
  simp [moving,stage,Tap.left,f]
  exact .same _ _

theorem lead_joint (D : Design Q (rate u)) (e : (Wire.onTap l).dev = .check t) :
    let a := Wire.onTap l
    Stage.Joint (stage hu D a.port.slot a.port.num (!a.left))
      (wireStage hu D ((Wire.route u hu Q).base l))
      (D.pos (Lattice.owner l) + read u ((Wire.route u hu Q).site l)) := by
  rw [← Wire.owns,Wire.site_eq]
  exact endpoint hu D e _

theorem lead_pinned (D : Design Q (rate u)) (e : (Wire.onTap l).dev = .check t)
    {P : Branches.Turn → Prop}
    (h : Stage.Works ε P (wireStage hu D ((Wire.route u hu Q).base l)))
    (q : Stage.Works ε P (stage hu D (Wire.onTap l).port.slot (Wire.onTap l).port.num
      (!(Wire.onTap l).left))) :
    let a := Wire.onTap l
    let wire := wireStage hu D ((Wire.route u hu Q).base l)
    let pin := read u ((Wire.route u hu Q).site l)
    wire.pose ε (D.pos (Lattice.owner l) + pin) =
      (pose D a.port.slot a.port.num ε (!a.left)).view pin ∧
    wire.pose ε (D.pos (Lattice.owner l) + pin) ∈ face d D a.port.slot a.port.num t ε (!a.left) := by
  dsimp only
  rw [← (lead_joint D e).saved q h,← Wire.owns,← side,apply_stage]
  exact ⟨rfl,Set.mem_image_of_mem _ (landed hu (Wire.onTap l) e _)⟩

end VertexDecision.Universal.PhysicalCheck
