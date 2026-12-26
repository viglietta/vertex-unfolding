import VertexDecision.UniversalGarageOpen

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

theorem spread_jaws (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) (up : Bool) :
    lifted h L D j (.face up true) (.face up false) := by
  let v : V2 := if up then (-1,0) else 0
  have vel : (Drive.drive h D j (piece (.face up true))).Speed v := by
    cases up
    · exact .fixed
    exact .endplate (Drive.bend h D j true true)
  have vel' : (Drive.drive h D j (piece (.face up false))).Speed (1,0) := by
    cases up <;> exact .endplate (Drive.bend h D j _ false)
  refine .inr ⟨v,((1,0):V2),vel,vel',?_⟩
  rw [core_face h,core_face h]
  apply Spread.offset
  refine ⟨(1,0),0,by cases up <;> norm_num [dot2,v],?_,?_⟩
  · intro y m
    have l := (jaw_envelope (Device.range large big) (subset_convexHull ℝ _ m)).1
    simpa [hand,dot2] using l
  intro y m
  have r := (jaw_envelope (Device.range large big) (subset_convexHull ℝ _ m)).1
  simpa [hand,dot2] using r

theorem jaws_clear (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) (up : Bool) (b f : Bool) (ne : b ≠ f) :
    lifted h L D j (.face up b) (.face up f) := by
  cases b <;> cases f
  · contradiction
  · exact Clear.swap (spread_jaws h large big D j up)
  · exact spread_jaws h large big D j up
  contradiction

theorem lower_cap (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) (b : Bool) :
    lifted h L D j .top (.face false b) := by
  left
  rw [core_face h,hub_eq h,ite_eq_right Bool.false_ne_true,add_zero]
  apply Set.disjoint_left.mpr
  intro y l r
  have lo := (Measure.cap_at (Device.range large big) (v:=liftAt D j)
    (Measure.moved (o:=startAt D j) (A:=addAt (liftAt D j)
      (Measure.pendantAt (1/L) (rate u^2))) l)).2.1
  have hi := (jaw_envelope (Device.range large big) (Measure.moved r)).2.2.2
  linarith only [lo,hi,(Measure.spec large D j).1.lo]

theorem cap_pair (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) (up b : Bool) :
    lifted h L D j .top (.face up b) := by
  cases up
  · exact lower_cap h large big D j b
  exact raise_cap h large big D j b

theorem stick_pair (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) (up b : Bool) (w : up = false → b ≠ true) :
    lifted h L D j .bar (.face up b) := by
  cases up
  · cases b
    · exact open_low h large big D j
    exact (w rfl rfl).elim
  exact open_high h large big D j b

end VertexDecision.Universal.Garage

