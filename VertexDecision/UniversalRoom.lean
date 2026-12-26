import VertexDecision.UniversalRoomDispatch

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

open Fabric.Wide (Profiles item origin menu charge Works)
open TileTime (stations)
variable {G : Profiles (stations h Q large big)}

theorem ports (g : Uses large big G) (l : LeadsOf u h Q) (a : Device.supported l.1) :
    Broad (item big (stations h Q large big) G (.inr (endpiece l)))
      (origin big (stations h Q large big) (.inr (endpiece l)) ((route u h Q).site l)) ∧
    (menu big (stations h Q large big) G).accepts (.inr (endpiece l)) ((route u h Q).site l) := by
  obtain ⟨w,f,c⟩ := project g (endpiece l) a
  change Broad _ _ ∧ (item big (stations h Q large big) G (.inr (endpiece l))).can
    (origin big (stations h Q large big) (.inr (endpiece l)) ((route u h Q).site l))
  rw [Broad,w,f,c,origin_eq h large big (endpiece l) a]
  exact (dispatch h large big l.1 a).choose_spec.ports l.2

theorem internal (g : Uses large big G) (p : Address Q) (a : Device.supported p)
    (k : Pin (StationPart p)) (v : k ∈ localPins h p) :
    charge big (stations h Q large big) G (k.map (atJob h p)) ∧
      (menu big (stations h Q large big) G).accepts (atJob h p k.dst) k.right := by
  obtain ⟨w,f,_⟩ := project g ⟨p,k.src⟩ a
  obtain ⟨w',f',c⟩ := project g ⟨p,k.dst⟩ a
  let S := stations h Q large big
  let A : Sheet u h Q := .inr ⟨p,k.src⟩
  let B : Sheet u h Q := .inr ⟨p,k.dst⟩
  change ((item big S G A).limit (origin big S A k.left) ≤ (item big S G B).width ∧
    (item big S G B).limit (origin big S B k.right) ≤ (item big S G A).width) ∧
    (item big S G B).can (origin big S B k.right)
  rw [w,f,w',f',c,origin_eq h large big ⟨p,k.src⟩ a,origin_eq h large big ⟨p,k.dst⟩ a]
  exact (dispatch h large big p a).choose_spec.internal k v

def join (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (fallback : ∀ k : Lattice.Parts Q, ¬Device.supported k.1 → ∀ e,
      Profile ((stations h Q large big).rest k e).rim) :
    Profiles (stations h Q large big) :=
  fun k e => if a : Device.supported k.1 then family h large big k a e else fallback k a e

theorem joined (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (fallback : ∀ k : Lattice.Parts Q, ¬Device.supported k.1 → ∀ e,
      Profile ((stations h Q large big).rest k e).rim) :
    Uses large big (join h large big fallback) := by
  intro k a e
  rw [join,dite_eq_left a]

theorem finish (g : Uses large big G)
    (wire : ∀ l : LeadsOf u h Q, ¬Device.supported l.1 →
      Broad (item big (stations h Q large big) G (.inr (endpiece l)))
        (origin big (stations h Q large big) (.inr (endpiece l)) ((route u h Q).site l)) ∧
      (menu big (stations h Q large big) G).accepts (.inr (endpiece l)) ((route u h Q).site l))
    (part : ∀ p : Address Q, ¬Device.supported p → ∀ k ∈ localPins h p,
      charge big (stations h Q large big) G (k.map (atJob h p)) ∧
      (menu big (stations h Q large big) G).accepts (atJob h p k.dst) k.right) :
    Works big (stations h Q large big) G := by
  constructor
  · intro l
    exact (em (Device.supported l.1)).elim (ports g l) (wire l)
  intro p
  exact (em (Device.supported p)).elim (internal g p) (part p)

end VertexDecision.Universal.Room
