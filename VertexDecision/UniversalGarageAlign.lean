import VertexDecision.UniversalGarageMount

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

theorem bar_hit (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q)
    (e : v.act (Supply.Bank.input u j.long) = liftAt D j) :
    hit h large big D j v .stick 0 = startAt D j ∧
    hit h large big D j v .stick (j.mark u h).tip = startAt D j + liftAt D j ∧
    hit h large big D j v .cap 0 = startAt D j + liftAt D j := by
  have s (x : XY) : origin big (stations h Q large big) (j.pack h .stick) x =
      Measure.mark j h large big .bar x := by
    rw [origin,show Piece.stick = piece .bar from rfl,(central_rim h large big j .bar).2]
    rfl
  have t : origin big (stations h Q large big) (j.pack h .cap) 0 =
      Measure.mark j h large big .top 0 := by
    rw [origin,show Piece.cap = piece .top from rfl,(central_rim h large big j .top).2]
    rfl
  obtain ⟨l,r⟩ := Measure.top_mark j h large big
  simp only [hit,s,t,pose,(Measure.base_mark j h large big).2,l,r,PhysicalHinge.turn_view,e]
  simp [Turn.act,show ((0,0):V2) = 0 by rfl]

theorem pin (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q)
    (e : v.act (Supply.Bank.input u j.long) = liftAt D j)
    (z : Pin Piece) (m : z ∈ (board h j).pins) :
    hit h large big D j v z.src z.left = contact D j z.dst ∧
    hit h large big D j v z.dst z.right = contact D j z.dst := by
  obtain ⟨f,l,r⟩ := bar_hit h large big D j e
  rcases SocketBlock.classify _ _ m with rfl|rfl|⟨up,i,_,rfl⟩
  · refine ⟨?_,f⟩
    change hit _ _ _ _ _ _ (.rack false (.arm true 17)) (j.pos u) = _
    rw [rack_hit]
    have z := hub_eq h D j false
    rw [ite_eq_right Bool.false_ne_true,add_zero] at z
    exact z
  · exact ⟨l,r⟩
  simp only [SocketBlock.seam,rack_hit]
  exact ⟨rfl,rfl⟩

theorem lead (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) (v : Turn) (up : Bool) :
    hit h large big D j v (.rack up .stem) ((route u h Q).site (j.lead h up)) =
      D.pos (Lattice.owner (j.lead h up)) + read u ((route u h Q).site (j.lead h up)) := by
  rw [rack_hit]
  cases up <;> rfl

theorem joint (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q)
    (e : v.act (Supply.Bank.input u j.long) = liftAt D j)
    (z : Pin Piece) (m : z ∈ (board h j).pins) :
    hit h large big D j v z.src z.left = hit h large big D j v z.dst z.right ∧
    convexHull ℝ (marks h large big D j v z.src) ∩ convexHull ℝ (marks h large big D j v z.dst) =
      {hit h large big D j v z.src z.left} := by
  obtain ⟨l,r⟩ := pin h large big D j e z m
  rw [l,r]
  exact ⟨rfl,Equipment.joint z m (equipment h large big D j e z.src) (equipment h large big D j e z.dst)⟩

end VertexDecision.Universal.Garage

