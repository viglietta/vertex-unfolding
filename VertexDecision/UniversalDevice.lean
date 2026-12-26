import VertexDecision.UniversalDevicePanel

noncomputable section
namespace VertexDecision.Universal.Device
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (rate read unit LeadsOf Address Leads Parts Member)
open Wire (Sheet Frame route)
open Ten.World (Pose)
open Lock.Plate (Perimeter)
open scoped Classical
set_option synthInstance.maxSize 16384

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u} {p : Address Q}
    {l : LeadsOf u h Q} {i : Fin 8} {z : Slot} {t : Build.Test} {L : ℚ} {x : XY}
open Regular (paired)
open VertexDecision.Universal.Lattice (StationPart blockAt)
variable {v : StationPart p} {k : Sheet u h Q}


set_option maxRecDepth 4096

def back {F : Type} {D : Board F} {q : F} (T : Fabric.Outline D u q) (x : V2) := x - T.origin

theorem back_pin {F : Type} {D : Board F} {q : F} (T : Fabric.Outline D u q) (x : XY) :
    back T (atCorner T.origin (unit u)⁻¹ x) = read u x := by
  simp [back,atCorner,Lattice.read]

theorem raw (C : Kit h L p) (v : StationPart p) :
    back (C.install v) '' Lock.Plate.corners (C.install v).rim = Lock.Plate.corners (C.data v).rim := by
  change (fun x => x - (C.data v).origin) '' Lock.Plate.corners (C.data v).centered = _
  rw [(C.data v).range,Set.image_image]
  simp [Raw.move]

theorem check_marks (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (f : z.used (n+3*m)) (e : Build.code Q z i = some (.check t)) (b : Bool) :
    let T := install h large big (⟨Lattice.address f e,b⟩ : Lattice.Parts Q) (.inr ⟨t,rfl⟩)
    back T '' Lock.Plate.corners T.rim = PhysicalCheck.marks (1/L) u z i t b :=
  raw (compareKit h large big f e) b

theorem hinge_marks (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (f : z.used (n+3*m)) (e : Build.code Q z 3 = some .hinge) (b : Member) :
    let T := install h large big (⟨Lattice.address f e,b⟩ : Lattice.Parts Q) (.inl rfl)
    back T '' Lock.Plate.corners T.rim = PhysicalHinge.marks (1/L) u z b :=
  raw (hingeKit h large big f e) b

theorem check_image (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (f : z.used (n+3*m)) (e : Build.code Q z i = some (.check t)) (b : Bool)
    (D : Design Q (rate u)) (ε : ℝ) :
    let T := install h large big (⟨Lattice.address f e,b⟩ : Lattice.Parts Q) (.inr ⟨t,rfl⟩)
    ((PhysicalCheck.pose D z i ε b).view ∘ back T) '' Lock.Plate.corners T.rim =
      PhysicalCheck.face (1/L) D z i t ε b := by
  dsimp only
  rw [Set.image_comp,check_marks h large big f e b]
  rfl

theorem hinge_image (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (f : z.used (n+3*m)) (e : Build.code Q z 3 = some .hinge) (b : Member) (Z : Pose) :
    let T := install h large big (⟨Lattice.address f e,b⟩ : Lattice.Parts Q) (.inl rfl)
    (Z.view ∘ back T) '' Lock.Plate.corners T.rim =
      Z.view '' PhysicalHinge.marks (1/L) u z b := by
  dsimp only
  rw [Set.image_comp,hinge_marks h large big f e b]

end VertexDecision.Universal.Device
