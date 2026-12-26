import VertexDecision.UniversalDeviceFork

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

def supported (p : Address Q) := p.val.dev = .hinge ∨ ∃ t, p.val.dev = .check t

def kit (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L) (p : Address Q)
    (e : supported p) : Kit h L p := by
  rcases p with ⟨⟨⟨z,i,b⟩,d,f,g⟩,r⟩
  change b = true at r
  subst b
  change z.used (n+3*m) at f
  change Build.code Q z i = some d at g
  cases d with
  | check t => exact compareKit h large big f g
  | hinge =>
    have j : i = 3 := Distance.hinge_index (Lattice.address f g) rfl
    subst i
    exact hingeKit h large big f g
  | bar long =>
    exfalso
    change Build.Device.bar long = .hinge ∨ ∃ t, Build.Device.bar long = .check t at e
    rcases e with b|⟨t,b⟩ <;> contradiction

def install (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L) (j : Lattice.Parts Q)
    (a : supported j.1) : Fabric.Outline (route u h Q).board u (.inr j) :=
  (kit h large big j.1 a).install j.2

theorem passive (a : supported p) (h : 0 < u) (v : StationPart p) :
    Decor.active (pass h p v) = false := by
  rcases p with ⟨⟨q,d,f,g⟩,r⟩
  change d = .hinge ∨ ∃ t, d = .check t at a
  rcases a with rfl|⟨t,rfl⟩ <;> rfl

theorem accepts (large : 10^9 ≤ u) (big : 40000 ≤ L) {sense : Sheet u h Q → Bool}
    (j : Lattice.Parts Q) (a : supported j.1) (s : Good sense j.1) :
    Guards sense L (.inr j) (install h large big j a) :=
  (kit h large big j.1 a).guards s j.2

theorem mounted (large : 10^9 ≤ u) (big : 40000 ≤ L) {sense : Sheet u h Q → Bool}
    (j : Lattice.Parts Q) (a : supported j.1) (s : Good sense j.1) :
    Regular.fitsAt sense L (.inr j) (install h large big j a) :=
  (accepts large big j a s).fits

theorem fixed (large : 10^9 ≤ u) (big : 40000 ≤ L) {sense : Sheet u h Q → Bool}
    (j : Lattice.Parts Q) (a : supported j.1) (s : Good sense j.1) :
    let T := install h large big j a
    ∀ k x, paired (.inr j) k x → ∀ z : Decor.active k = true,
    Ten.Opening.Roof L ((embed (((Fabric.connectors h Q).part k z).axes (sense k) x)
      (atCorner T.origin (unit u)⁻¹ x) (Fabric.factor L)) ⁻¹' Lock.Plate.corners T.rim) :=
  fun k x g b => (accepts large big j a s k x g b).roof

theorem check_ready (large : 10^9 ≤ u) (big : 40000 ≤ L) {sense : Sheet u h Q → Bool}
    (j : Lattice.Parts Q) (q : j.1.val.dev = .check t)
    (s : ∀ b : Leads u h j.1,
      sense (outlet ⟨j.1,b⟩) = PhysicalCheck.hand j.1.val.port.slot j.1.val.port.num) :
    Regular.fitsAt sense L (.inr j) (install h large big j (.inr ⟨t,q⟩)) :=
  mounted large big j _ (fun b => (s b).trans (by rw [want,q]))

theorem hinge_ready (large : 10^9 ≤ u) (big : 40000 ≤ L) {sense : Sheet u h Q → Bool}
    (j : Lattice.Parts Q) (q : j.1.val.dev = .hinge)
    (s : ∀ b : Leads u h j.1, sense (outlet ⟨j.1,b⟩) = true) :
    Regular.fitsAt sense L (.inr j) (install h large big j (.inl q)) :=
  mounted large big j _ (fun b => (s b).trans (by rw [want,q]))

end VertexDecision.Universal.Device
