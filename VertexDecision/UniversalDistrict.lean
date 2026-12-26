import VertexDecision.UniversalDistrictPins

noncomputable section
namespace VertexDecision.Universal.District
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (read rate Member LeadsOf Address Parts endpiece)
open Distance (Routed Box Bounded near_iff)
open Wire (Sheet route)
open Ten.World (Pose)
open Ten.End (Range)
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {D : Design Q (rate u)} {M : Sheet u h Q → Motion} {L : ℚ}
    {z : Slot} {i : Fin 8} {t : Build.Test} {k : Lattice.Parts Q}
    {A B : Set V2} {p x y c l r : V2} {b up key : Bool}
    {s d δ : ℝ} {S : LeadsOf u h Q}

open PhysicalHinge (Direct shift shift_view Installed)
open UniversalWrite (Spread)
open VertexDecision.Universal.Lattice (StationPart blockAt Leads)
variable {large : 10^9 ≤ u} {big : 40000 ≤ L} {a : Address Q} {g : Device.supported a}
    {Z : StationPart a → Pose} {v : StationPart a → V2}

def recentered (Y : Pose) (o : V2) : Pose :=
  ⟨Y.view (-o),Y.u,Y.v,Y.axes⟩

theorem recentered_view (Y : Pose) (o x : V2) : (recentered Y o).view x = Y.view (x-o) := by
  ext <;> simp [recentered,Pose.view,Lock.place] <;> ring

theorem recentered_direct {Y : Pose} (e : Direct Y) (o : V2) : Direct (recentered Y o) := by
  intro x y z
  rw [recentered_view,recentered_view,recentered_view,e,sub_sub_sub_cancel_right,
    sub_sub_sub_cancel_right]

theorem recentered_corner (Y : Pose) (o : V2) (u : ℤ) (x : XY) :
    (recentered Y o).view (atCorner o (Lattice.unit u)⁻¹ x) = Y.view (read u x) := by
  rw [recentered_view,atCorner,add_sub_cancel_left]
  rfl

theorem recentered_shape {F : Type} {K : Board F} {i : F}
    (Y : Pose) (T : Fabric.Outline K u i) :
    (recentered Y T.origin).view '' Lock.Plate.corners T.rim = Y.view '' Awning.corners T := by
  rw [Awning.corners,Set.image_image]
  apply Set.image_congr
  exact fun x _ => recentered_view Y _ x

def tileAt (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L) {a : Address Q}
    (g : Device.supported a) (j : StationPart a) :=
  (Beam.panel h Q large big).rest (.inr ⟨a,j⟩) (Device.passive g h j)

def poseAt (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L) {a : Address Q}
    (g : Device.supported a) (Z : StationPart a → Pose) (j : StationPart a) :=
  recentered (Z j) (tileAt h large big g j).origin

theorem Plan.placed (P : Plan D h large big g Z v) (j : StationPart a) :
    let T := tileAt h large big g j
    let Y := poseAt h large big g Z j
    Direct Y ∧ Y.view '' Lock.Plate.corners T.rim = fieldSet h large big g Z j ∧
    Window D h large big ⟨a,j⟩ (Y.view '' Lock.Plate.corners T.rim) ∧
    ∀ x : XY, Y.view (atCorner T.origin (Lattice.unit u)⁻¹ x) = (Z j).view (read u x) := by
  intro T Y
  have eql : Y.view '' Lock.Plate.corners T.rim = fieldSet h large big g Z j :=
    recentered_shape (Z j) T
  exact ⟨recentered_direct (P.direct _) _,eql,by rw [eql]; exact P.windows j,
    recentered_corner _ _ _⟩

end VertexDecision.Universal.District
