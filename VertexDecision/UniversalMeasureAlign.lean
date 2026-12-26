import VertexDecision.UniversalMeasurePins

noncomputable section
namespace VertexDecision.Universal.Measure
open Flare Ten.End UniversalWrite
open Lock.Plate (hand)
open PhysicalHinge (Direct turn turn_view turn_direct shift shift_view shift_direct)
open Ten.World (Pose)
open Branches (Turn)
open Supply.Bank (input)
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option Elab.async false

variable {d δ t : ℝ} {u : ℤ} {x y o v w : V2} {up b : Bool}

open Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (read unit rate)
open Supply.Bank (climb)
open Brace (Job)
open scoped Classical
set_option synthInstance.maxSize 16384

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {L : ℚ} {h : 0 < u}
    {q : Pull} {a : Turn}

variable {j : Job Q} {i k : Part} {s t' : XY} {Z : Part → Pose}

def mark (j : Job Q) (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (i : Part) (p : XY) :=
  atCorner (chosen j h large big i).origin (unit u)⁻¹ p

theorem base_mark (j : Job Q) (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L) :
    mark j h large big (.face false true) (j.pos u) = 0 ∧
    mark j h large big .bar 0 = 0 := by
  rw [mark,mark,face_fit,bar_fit]
  simp [Brace.Job.jawplate,Beam.plate,Jaw.offset,atCorner,SocketBlock.center,Lattice.unit,realPt]

theorem top_mark (j : Job Q) (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L) :
    mark j h large big .bar (j.mark u h).tip = input u j.long ∧
    mark j h large big .top 0 = 0 := by
  rw [mark,mark,bar_fit,cap_fit]
  simp only [Beam.plate,atCorner,zero_add]
  exact ⟨(Supply.Bank.goal h j.long).read_eq h,Beam.read_zero u⟩

theorem rear_mark (j : Job Q) (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L) (up b : Bool) :
    mark j h large big (.face up b) (j.pin u up (.arm b 17)) = Jaw.rear b := by
  rw [mark,face_fit]
  have w : SocketBlock.post up (.arm b 17) = Bar.joint (.arm b 17) := by
    cases up <;> cases b <;> decide
  unfold Brace.Job.pin Brace.atPin Fabric.Tines.rackPoint Brace.Job.hub
  rw [w]
  exact Jaw.location (SocketBlock.scale_pos (show 0 < u^4 from pow_pos h _)) (j.pos u) up _

variable {large : 10^9 ≤ u} {big : 40000 ≤ L}

def hit (j : Job Q) (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (Z : Part → Pose) (i : Part) (p : XY) := (Z i).view (mark j h large big i p)

theorem joined (A : Arrangement (rims j h large big) o v (input u j.long) q Z)
    (g : Join j h i k s t') :
    hit j h large big Z i s = hit j h large big Z k t' ∧
    Meets v i k (hit j h large big Z i s - o) := by
  rcases joins g with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · obtain ⟨l,r⟩ := base_mark j h large big
    simp [hit,l,r,A.start,Meets,Pair]
  obtain ⟨l,r⟩ := top_mark j h large big
  simp [hit,l,r,A.finish,Meets,Pair]

theorem entrance_mark (A : Arrangement (rims j h large big) o v (input u j.long) q Z)
    (up b : Bool) :
    hit j h large big Z (.face up b) (j.pin u up (.arm b 17)) =
      o + jawAt v q up b + Jaw.rear b := by
  rw [hit,rear_mark,A.rear]

end VertexDecision.Universal.Measure
