import VertexDecision.UniversalRoomRoster

noncomputable section
namespace VertexDecision.Universal.Room
open Flare Trace Trace.Build Tilt
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (read rate unit Member LeadsOf Address StationPart blockAt)
open Wire (Sheet route)
open Ten.World (Pose)
open Ten.End Ten.Contact
open Travel (Profile Broad)
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {z : Slot} {i : Fin 8} {t : Build.Test} {b up : Bool}
    {xs : List V2} {d s δ w : ℝ} {j : Member} {x y p v : V2} {T : Pose}
    {r : Device.Raw u} {large : 10^9 ≤ u} {big : 40000 ≤ L}

open VertexDecision.Universal.Lattice (endpiece)
open Fabric.Wide (atJob localPins)
variable {p₀ : Address Q} {a : Device.supported p₀}

theorem dispatch (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (p : Address Q) (a : Device.supported p) :
    ∃ G, Roster (Device.kit h large big p a) G := by
  rcases p with ⟨⟨⟨z,i,b⟩,d,f,c⟩,w⟩
  change b = true at w
  subst b
  change z.used (n+3*m) at f
  change Build.code Q z i = some d at c
  cases d with
  | check t => exact check_roster h large big f c
  | hinge =>
    have j : i = 3 := Distance.hinge_index (Lattice.address f c) rfl
    subst i
    exact hinge_roster h large big f c
  | bar long =>
    change Build.Device.bar long = .hinge ∨ ∃ t, Build.Device.bar long = .check t at a
    rcases a with m|⟨_,m⟩ <;> contradiction

open Fabric.Wide (Profiles item origin menu charge adjust adjust_width adjust_limit adjust_can)
open TileTime (stations)
variable {k : Lattice.Parts Q}

theorem assigned (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (k : Lattice.Parts Q) (a : Device.supported k.1)
    (e : Decor.active (u:=u) (h:=h) (.inr k) = false) :
    (stations h Q large big).rest k e = Device.install h large big k a := by
  change (Beam.partAt (h:=h) large big k e).val = _
  unfold Beam.partAt
  split
  · rfl
  contradiction

def family (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (k : Lattice.Parts Q) (a : Device.supported k.1)
    (e : Decor.active (u:=u) (h:=h) (.inr k) = false) :
    Profile ((stations h Q large big).rest k e).rim :=
  adjust (congrArg Fabric.Outline.rim (assigned h large big k a e))
    ((dispatch h large big k.1 a).choose k.2)

def Uses (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (G : Profiles (stations h Q large big)) :=
  ∀ k : Lattice.Parts Q, ∀ a : Device.supported k.1, ∀ e, G k e = family h large big k a e

abbrev raw (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (k : Lattice.Parts Q) (a : Device.supported k.1) :=
  (Device.kit h large big k.1 a).data k.2

abbrev localProfile (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (k : Lattice.Parts Q) (a : Device.supported k.1) :=
  (dispatch h large big k.1 a).choose k.2

variable {G : Profiles (stations h Q large big)}

theorem origin_eq (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (k : Lattice.Parts Q) (a : Device.supported k.1) :
    origin big (stations h Q large big) (.inr k) = seat (raw h large big k a) := by
  have q : Decor.active (u:=u) (h:=h) (.inr k) = false := Device.passive a h k.2
  have e : ¬ Decor.active (u:=u) (h:=h) (.inr k) = true := Bool.eq_false_iff.mp q
  erw [origin,Fabric.Wide.part,Fabric.Wide.sheet,dite_eq_right e]
  change atCorner ((stations h Q large big).rest k q).origin _ = _
  rw [assigned h large big k a]
  rfl

theorem project (g : Uses large big G) (k : Lattice.Parts Q) (a : Device.supported k.1) :
    let P := item big (stations h Q large big) G (.inr k)
    let R := localProfile h large big k a
    P.width = R.width ∧ P.limit = R.limit ∧ P.can = R.can := by
  have q : Decor.active (u:=u) (h:=h) (.inr k) = false := Device.passive a h k.2
  have e : ¬ Decor.active (u:=u) (h:=h) (.inr k) = true := Bool.eq_false_iff.mp q
  dsimp only
  erw [item,dite_eq_right e,adjust_width,adjust_limit,adjust_can]
  let R := localProfile h large big k a
  change (G k q).width = R.width ∧ (G k q).limit = R.limit ∧ (G k q).can = R.can
  erw [g k a,family,adjust_width,adjust_limit,adjust_can]
  exact ⟨rfl,rfl,rfl⟩

end VertexDecision.Universal.Room
