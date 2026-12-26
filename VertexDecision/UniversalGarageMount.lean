import VertexDecision.UniversalGaragePlan
import VertexDecision.UniversalCanopyDistrict

noncomputable section
namespace VertexDecision.Universal.Garage
open Flare Trace.Build UniversalWrite
open Trace (Slot focus)
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (read unit rate LeadsOf endpiece)
open Brace (Job)
open Bar (Node)
open SocketBlock (Piece)
open Wire (Sheet route)
open Distance (Box Bounded near_iff)
open Ten.Opening (Allowed)
open Ten.World (Pose)
open Branches (Turn)
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {up b f k : Bool} {D : Design Q (rate u)} {j : Job Q} {L : ℚ}
    {large : 10^9 ≤ u} {big : 40000 ≤ L} {i r : Node} {x y c : V2}
    {A B : Set V2} {a : ℕ → Turn} {N w : ℕ} {δ : ℝ}

open Measure (Part addAt startAt liftAt piece rims common)
open Lock.Plate (hand)
variable {p q : Piece}

open TileTime (stations preset)
open Fabric.Wide (part origin)
open PhysicalHinge (shift shift_view Direct turn)
variable {v : Turn}

def pose (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) (v : Turn) : Piece → Pose
  | .rack up i => shift (Drive.offset D j up - (Fabric.Wide.part big (stations h Q large big) (j.tile h up i)).origin)
  | .stick => turn (startAt D j) v
  | .cap => turn (startAt D j + liftAt D j) Measure.upright

def marks (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) (v : Turn) (p : Piece) :=
  (pose h large big D j v p).view '' Lock.Plate.corners
    (Fabric.Wide.part big (stations h Q large big) (j.pack h p)).rim

def hit (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) (v : Turn) (p : Piece) (z : XY) :=
  (pose h large big D j v p).view (origin big (stations h Q large big) (j.pack h p) z)

theorem direct (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) (v : Turn) (p : Piece) :
    Direct (pose h large big D j v p) := by
  cases p
  · exact PhysicalHinge.shift_direct _
  · exact PhysicalHinge.turn_direct _ _
  exact PhysicalHinge.turn_direct _ _

theorem rack_hit (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) (v : Turn) (up : Bool) (i : Node) (z : XY) :
    hit h large big D j v (.rack up i) z = Drive.offset D j up + read u z := by
  rw [hit,pose,shift_view,origin,atCorner,Lattice.read]
  unfold Job.tile
  abel

theorem rack_marks (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) (v : Turn) (up : Bool) (i : Node) :
    marks h large big D j v (.rack up i) =
      addAt (Drive.offset D j up) (Canopy.marks big (stations h Q large big) (j.tile h up i)) := by
  simp only [marks,pose,Job.tile,Canopy.marks,addAt,Set.image_image]
  apply Set.image_congr
  intro x _
  rw [shift_view]
  abel

theorem active_marks (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (j : Job Q) (up : Bool) (e : Decor.short i = true) :
    Canopy.marks big (stations h Q large big) (j.tile h up i) = hub h L j up i e := by
  have g := Fabric.Wide.live (Fabric.connectors h Q) h big preset
    (Fabric.Wide.panel big (stations h Q large big)) (j.tile h up i) e
  simp only [Canopy.marks,Fabric.Wide.part,g.1,g.2]
  rfl

theorem rack_equipment (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) (v : Turn) (up : Bool) (i : Node) :
    Rack h large big D j up i true (marks h large big D j v (.rack up i)) := by
  rw [rack_marks]
  cases e : Decor.short i
  · have g := Canopy.passive (h:=h) (z:=⟨j.name,.rack up i⟩) large big e
    simp only [Canopy.marks,Job.tile,Job.pack,g.1,g.2]
    exact .passive e
  rw [active_marks h large big j up e]
  exact .spine e

theorem central_rim (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (j : Job Q) (i : Part) :
    (Fabric.Wide.part big (stations h Q large big) (j.pack h (piece i))).rim = rims j h large big i ∧
    (Fabric.Wide.part big (stations h Q large big) (j.pack h (piece i))).origin =
      (Measure.chosen j h large big i).origin :=
  Canopy.passive (h:=h) (z:=⟨j.name,piece i⟩) large big (Measure.passive h j i)

theorem equipment (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) (e : v.act (Supply.Bank.input u j.long) = liftAt D j)
    (p : Piece) : Equipment h large big D j p true (marks h large big D j v p) := by
  cases p with
  | rack up i => exact .rack (rack_equipment h large big D j v up i)
  | stick =>
    rw [marks,show Piece.stick = piece .bar from rfl,(central_rim h large big j .bar).1,
      ← show core D j L .bar = (pose h large big D j v (piece .bar)).view '' Lock.Plate.corners (rims j h large big .bar) by
        have m := stage_image h large big D j e .bar 0
        rw [show (Drive.drive h D j (piece .bar)).pose 0 = id from rfl,Set.image_id] at m
        exact m]
    exact .stick
  | cap =>
    rw [marks,show Piece.cap = piece .top from rfl,(central_rim h large big j .top).1,
      ← show core D j L .top = (pose h large big D j v (piece .top)).view '' Lock.Plate.corners (rims j h large big .top) by
        have m := stage_image h large big D j e .top 0
        rw [show (Drive.drive h D j (piece .top)).pose 0 = id from rfl,Set.image_id] at m
        exact m]
    exact .cap

end VertexDecision.Universal.Garage

