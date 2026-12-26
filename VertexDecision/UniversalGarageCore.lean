import VertexDecision.UniversalGarageWindow
import VertexDecision.UniversalDriveRack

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

def core (D : Design Q (rate u)) (j : Job Q) (L : ℚ) (i : Part) :=
  addAt (startAt D j) (Measure.flat (1/L) (rate u^2) (liftAt D j) (common 0) i)

theorem core_face (h : 0 < u) (D : Design Q (rate u)) (j : Job Q) (L : ℚ) (up b : Bool) :
    core D j L (.face up b) =
      addAt (center D j up) (Jaw.vertices (1/L) (rate u^2) up b) := by
  rw [core,Measure.flat,addAt,addAt,Set.image_image,addAt,hub_eq h]
  have eq : Measure.jawAt (liftAt D j) (common 0) up b = if up then liftAt D j else 0 := by
    simp [Measure.jawAt,Measure.common,show ((0,0):V2) = 0 by rfl]
  rw [eq]
  simp only [add_assoc]

theorem Rack.face (s : Rack h large big D j up (.arm f 17) k A) :
    k = true ∧ A = core D j L (.face up f) := by
  cases s with
  | passive p =>
    refine ⟨rfl,?_⟩
    erw [jaw_panel h large big D j up f,core_face h]
  | _ => contradiction

theorem narrow_stick (h : 0 < u) (large : 10^9 ≤ u)
    (e : x ∈ convexHull ℝ (core D j L .bar)) : Narrow D j x := by
  have g := (Measure.spec large D j).1
  have z := Measure.beam_hull g (Measure.moved (A:=Measure.stick (liftAt D j)) (o:=startAt D j) e)
  have l := abs_le.mp z.1
  have r := abs_le.mp z.2
  simp only [Prod.fst_sub,Prod.snd_sub] at l r
  constructor
  · intro up
    cases up <;> simp [hub_eq h,abs_le] <;>
      constructor <;> linarith only [l,r,g.hi]
  · simp [hub_eq h]
    linarith only [l]
  simp [hub_eq h]
  linarith only [r]

theorem narrow_cap (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (e : x ∈ convexHull ℝ (core D j L .top)) : Narrow D j x := by
  have g := (Measure.spec large D j).1
  have q : x-startAt D j ∈ Measure.cap (1/L) (rate u^2) (liftAt D j) :=
    Measure.moved (o:=startAt D j) (A:=addAt (liftAt D j) (Measure.pendantAt (1/L) (rate u^2))) e
  obtain ⟨w,l,r⟩ := Measure.cap_at (Device.range large big) q
  simp only [Prod.fst_sub,Prod.snd_sub,abs_le] at w l r
  constructor
  · intro up
    cases up <;> simp [hub_eq h,abs_le] <;>
      constructor <;> linarith only [w,r,abs_le.mp g.tiny]
  · simp [hub_eq h]
    linarith only [l,g.lo]
  simp [hub_eq h]
  linarith only [r]

theorem core_stage (h : 0 < u) (D : Design Q (rate u)) (j : Job Q) (L : ℚ) (i : Part)
    (t : ℝ) :
    (Drive.drive h D j (piece i)).pose t '' core D j L i =
      addAt (startAt D j) (Measure.flat (1/L) (rate u^2) (liftAt D j) (common t) i) := by
  cases i with
  | bar | top => exact Set.image_id _
  | face up b =>
    simp only [core,Measure.flat,addAt,Set.image_image,piece,Drive.drive]
    apply Set.image_congr
    intro x _
    rw [Drive.moved]
    simp only [Measure.jawAt,common,ite_self,mul_zero,show ((0,0):V2) = 0 by rfl,add_zero]
    abel

theorem stage_image (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) {v : Turn}
    (eq : v.act (Supply.Bank.input u j.long) = liftAt D j) (i : Part) (t : ℝ) :
    (Drive.drive h D j (piece i)).pose t '' core D j L i =
    (Measure.place (startAt D j) (liftAt D j) v (common t) i).view ''
      Lock.Plate.corners (rims j h large big i) := by
  rw [core_stage,Measure.rims_eq,Measure.outline eq]

theorem exact_core (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) (i r : Part) (ne : i ≠ r) (t : ℝ) (pos : 0 < t) (x : V2) :
    x ∈ convexHull ℝ ((Drive.drive h D j (piece i)).pose t '' core D j L i) ∩
      convexHull ℝ ((Drive.drive h D j (piece r)).pose t '' core D j L r) ↔
      Measure.Meets (liftAt D j) i r (x-startAt D j) := by
  obtain ⟨v,w,z⟩ := Measure.install h large big D j
  rw [stage_image h large big D j w,stage_image h large big D j w]
  exact (z (common t) (Measure.uniform pos)).poses.exact i r ne x

end VertexDecision.Universal.Garage

