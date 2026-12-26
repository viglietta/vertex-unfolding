import VertexDecision.UniversalPhysicalCheckUniform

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

variable {L : ℝ} {hu : 0 < u} {a : Tap Q} {l : LeadsOf u hu Q}

open Filter _root_.Topology
variable {c r : ℝ} {b : Bool}
    {used : z.used (n+3*m)} {code : Build.code Q z i = some (.check t)}

open Branches
open Connector (long short)
open VertexDecision.Universal.Lattice (Address)

def hand (z : Slot) (i : Fin 8) :=
  if i.val < 4 then if i = 1 then z.swap else !z.swap
  else if i = 4 ∨ i = 6 then false else true

theorem hand_axis (z : Slot) (i : Fin 8) (b : Bool) :
    decide (Lock.perp (panel z i b).v ≠ (panel z i b).u) = hand z i := by
  cases b <;> simp only [panel,hand,transverseAxis,inward]
  all_goals
    split_ifs <;> cases c : z.swap <;>
      norm_num [Lock.perp,Trace.tangent,Trace.transverse,c,Slide.E,Slide.N,Prod.ext_iff]

theorem hand_sense (e : (Wire.onTap l).dev = .check t) :
    sense l = hand (Wire.onTap l).port.slot (Wire.onTap l).port.num := by
  have g : Fabric.across (Wire.loc (Wire.mouth l)) (Wire.endAt l) = Lock.perp (leadAxis l).v := by
    rw [← direction e]
    ext <;> simp [Fabric.across,Fabric.shaft,Lock.perp,realPt,Trunk.transverse]
  rw [sense,g]
  exact hand_axis _ _ _

theorem hand_lead (hu : 0 < u) (f : z.used (n+3*m))
    (e : Build.code Q z i = some (.check t)) (b : Bool) :
    sense (lead hu f e b) = hand z i := by
  cases b
  · exact hand_sense (lead_dev hu f e false)
  exact hand_sense (lead_dev hu f e true)

theorem canonical {k : Address Q} (e : k.val.dev = .check t) :
    Lattice.address k.val.use (k.val.assigned.trans (congrArg some e)) = k := by
  apply Subtype.ext
  apply Tap.unique
  change (⟨k.val.port.slot,k.val.port.num,true⟩ : Port) = k.val.port
  exact congrArg (Port.mk k.val.port.slot k.val.port.num) k.property.symm

theorem lead_complete (e : l.1.val.dev = .check t) :
    ∃ b, lead hu l.1.val.use (l.1.val.assigned.trans (congrArg some e)) b = l := by
  rcases l with ⟨⟨⟨⟨z,i,b⟩,d,f,h⟩,g⟩,x⟩
  change b = true at g
  change d = .check t at e
  subst b d
  rcases x with x|x <;> change Fin 1 at x
  · exact ⟨false,congrArg (fun j : Fin 1 => Sigma.mk (Lattice.address f h) (Sum.inl j) :
      Fin 1 → LeadsOf u hu Q) (Subsingleton.elim _ x)⟩
  exact ⟨true,congrArg (fun j : Fin 1 => Sigma.mk (Lattice.address f h) (Sum.inr j) :
    Fin 1 → LeadsOf u hu Q) (Subsingleton.elim _ x)⟩

theorem lead_pin (hu : 0 < u) (D : Design Q (rate u)) (f : z.used (n+3*m))
    (e : Build.code Q z i = some (.check t)) (b : Bool) :
    leadPin D (lead hu f e b) = pin D z i 0 b := by
  cases b
  · exact pin_at D (lead_dev hu f e false)
  exact pin_at D (lead_dev hu f e true)

theorem Together.connected {P : Turn → Prop} (h : Together hu L D ε P) (f : z.used (n+3*m))
    (e : Build.code Q z i = some (.check t)) (b : Bool) :
    let l := lead hu f e b
    wireView hu D ε ((Wire.route u hu Q).base l) ((Wire.route u hu Q).site l) =
      pin D z i ε b := by
  let l := lead hu f e b
  let x := (Wire.route u hu Q).base l
  have main : Stage.Works ε P (stage hu D z i b) :=
    h.works (.inr (Lattice.address f e,b))
  have support : Stage.Works ε P (wireStage hu D x) := h.works (.inl x)
  have eq := ((lead_saved hu D f e b).saved main support).symm
  rw [lead_pin, pin, apply_stage] at eq
  have v : Distance.owner x = Lattice.owner l := Wire.owns l
  change (wireStage hu D x).pose ε (D.pos (Distance.owner x) + Lattice.read u ((Wire.route u hu Q).site l)) = _
  rw [v]
  change (wireStage hu D x).pose ε (leadPin D (lead hu f e b)) = _
  rw [lead_pin]
  exact eq

theorem Together.panels {P : Turn → Prop} (h : Together hu L D ε P) (f : z.used (n+3*m))
    (e : Build.code Q z i = some (.check t)) : Trial hu L D f e ε :=
  h.tests (Lattice.address f e) t rfl

structure Installed (hu : 0 < u) (L : ℝ) (D : Design Q (rate u)) (f : z.used (n+3*m))
    (e : Build.code Q z i = some (.check t)) : Prop where
  perimeter : ∀ b, Lock.Plate.Perimeter (plate (1/L) u z i t b)
  size : ∀ b, (plate (1/L) u z i t b).length = 10
  stock : ∀ b, ∀ x ∈ Wire.stock u hu z i (.check t) b,
    read u x ∈ convexHull ℝ (marks (1/L) u z i t b)
  corners : ∀ b k, read u (Wire.seat u z i (.check t) (!b) k) ∈ marks (1/L) u z i t b
  receives : ∀ b, let l := lead hu f e b
    Ten.World.Receiver ((embed (Fabric.view (Wire.finish l) (sense l) true)
      (read u ((Wire.route u hu Q).site l)) (Fabric.factor L)) ⁻¹'
      convexHull ℝ (marks (1/L) u z i t b)) L
  joints : ∀ b, let l := lead hu f e b
    Stage.Joint (stage hu D z i b) (wireStage hu D ((Wire.route u hu Q).base l)) (leadPin D l)
  direct : ∀ ε b, Direct (pose D z i ε b)
  retreat : Spread (face (1/L) D z i t 0 false) (face (1/L) D z i t 0 true) 0 (inward z i)
  travel : ∀ b ε x, (stage hu D z i b).pose ε ((pose D z i 0 b).view x) =
    (pose D z i ε b).view x
  margin : ∀ ε, Separation (face (1/L) D z i t ε false) (face (1/L) D z i t ε true)
    (normal z i t) (slack D z i t + ε)
  clear : ∀ ε : ℝ, 0 < ε → Disjoint (convexHull ℝ (face (1/L) D z i t ε false))
    (convexHull ℝ (face (1/L) D z i t ε true))
  exact : Distance.Bounded D (1/100) →
    (Disjoint (convexHull ℝ (face (1/L) D z i t 0 false))
      (convexHull ℝ (face (1/L) D z i t 0 true)) ↔ 0 < slack D z i t)
  placed : ∀ᶠ ε : ℝ in 𝓝[>] 0, Trial hu L D f e ε

theorem install (large : 10^9 ≤ u) (big : 40000 ≤ L) (D : Design Q (rate u))
    (f : z.used (n+3*m)) (e : Build.code Q z i = some (.check t)) :
    Installed (Lattice.positive large) L D f e := by
  have h := Lattice.positive large
  have sm := Lattice.tiny large
  have a := params (show 10000 ≤ L by linarith) sm.1 (sm.2.trans (by norm_num))
  exact ⟨rich a z i t,count _ _ _ _ _,controls h a _ _ _,receiver h _ _ _,
    lead_receiver a h f e,lead_saved h D f e,oriented D z i,spread a D f e,
    apply_stage h D z i,projection a D e,fun _ => separated a D f e,
    fun b => disjoint_iff a b f e,trial large big D f e⟩

theorem station (large : 10^9 ≤ u) (big : 40000 ≤ L) (D : Design Q (rate u))
    (k : Address Q) (e : k.val.dev = .check t) :
    Installed (Lattice.positive large) L D k.val.use
      (k.val.assigned.trans (congrArg some e)) := install large big D _ _

end VertexDecision.Universal.PhysicalCheck
