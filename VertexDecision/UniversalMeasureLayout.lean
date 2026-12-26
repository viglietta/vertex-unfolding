import VertexDecision.UniversalMeasurePlan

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

variable {q : Pull} {a : Turn}

theorem translated {A : Set V2} : x ∈ convexHull ℝ (addAt o A) ↔ x-o ∈ convexHull ℝ A := by
  refine ⟨moved,fun e => ?_⟩
  rw [addAt,StrictTree.move_hull (f:=(o + ·)) (by intro x y; simp)]
  exact ⟨x-o,e,by simp⟩

def face (B : Part → List V2) (Z : Part → Pose) (i : Part) :=
  convexHull ℝ ((Z i).view '' Lock.Plate.corners (B i))

structure Arrangement (B : Part → List V2) (o v w : V2) (q : Pull) (Z : Part → Pose) : Prop where
  proper : ∀ i, Direct (Z i)
  start : (Z (.face false true)).view 0 = o ∧ (Z .bar).view 0 = o
  finish : (Z .bar).view w = o+v ∧ (Z .top).view 0 = o+v
  rear : ∀ up b, (Z (.face up b)).view (Jaw.rear b) = o + jawAt v q up b + Jaw.rear b
  follow : ∀ up b, Z (.face up b) = PhysicalHinge.shift (o+jawAt v q up b)
  cap_pose : Z .top = turn (o+v) upright
  pins : (0:V2) ∈ Lock.Plate.corners (B .bar) ∧ w ∈ Lock.Plate.corners (B .bar) ∧
    (0:V2) ∈ Lock.Plate.corners (B .top) ∧
    ∀ up b, (0:V2) ∈ Lock.Plate.corners (B (.face up b)) ∧ Jaw.rear b ∈ Lock.Plate.corners (B (.face up b))
  exact : ∀ i j, i ≠ j → ∀ x, x ∈ face B Z i ∩ face B Z j ↔ Meets v i j (x-o)

theorem assembled (r : Range d δ) (g : Span v) (p : Opens q) (e : a.act w = v) (o : V2) :
    Arrangement (rim d δ w) o v w q (place o v a q) := by
  refine ⟨direct _ _ _ _,root o v a p,end_pin e o q,entrance _ _ _ _,fun _ _ => rfl,rfl,
    pin_corners _ _ _,?_⟩
  intro i j ne x
  rw [Set.mem_inter_iff,face,face,outline e,outline e,translated,translated]
  exact contacts (clear r g p) i j ne _

theorem realize (r : Range d δ) (g : Span v) (len : sq2 v = sq2 w) (o : V2) :
    ∃ a : Turn, a.act w = v ∧ ∀ q, Opens q →
      Arrangement (rim d δ w) o v w q (place o v a q) := by
  have pos : 0 < sq2 w := by
    rw [← len,sq2,dot2]
    nlinarith only [g.lo,sq_nonneg v.1,sq_nonneg (v.2-99)]
  obtain ⟨a,f,_⟩ := Retreat.seek pos len
  exact ⟨a,f,fun q p => assembled r g p f o⟩

end VertexDecision.Universal.Measure
