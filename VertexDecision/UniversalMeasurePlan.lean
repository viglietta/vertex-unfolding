import VertexDecision.UniversalMeasureCenter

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

def rim (d δ : ℝ) (w : V2) : Part → List V2
  | .bar => Beam.body w
  | .top => Beam.hat d δ
  | .face up b => Brace.jaw d δ up b

def upright : Turn := ⟨4/5,3/5,by norm_num⟩

def place (o v : V2) (a : Turn) (q : Pull) : Part → Pose
  | .bar => turn o a
  | .top => turn (o+v) upright
  | .face up b => shift (o+jawAt v q up b)

theorem direct (o v : V2) (a : Turn) (q : Pull) (i : Part) : Direct (place o v a q i) := by
  cases i
  · exact turn_direct _ _
  · exact turn_direct _ _
  exact shift_direct _

theorem swings (a : Turn) (w x : V2) :
    a.act (Beam.shapeAt w x) = Beam.shapeAt (a.act w) x := by
  ext <;> simp [Turn.act,Beam.shapeAt] <;> ring

theorem stick_image (e : a.act w = v) (o : V2) :
    (turn o a).view '' stick w = addAt o (stick v) := by
  rw [stick,stick,Beam.body,Beam.body,PhysicalHinge.corners_map,PhysicalHinge.corners_map,
    addAt,Set.image_image,Set.image_image]
  simp only [turn_view,swings,e]

theorem cap_image (o v : V2) (d δ : ℝ) :
    (turn (o+v) upright).view '' Lock.Plate.corners (Beam.hat d δ) =
      addAt o (addAt v (pendantAt d δ)) := by
  have f (x : V2) : upright.act (Beam.reset x) = x := by
    ext <;> simp [upright,Turn.act,Beam.reset] <;> ring
  rw [Beam.hat,PhysicalHinge.corners_map,PhysicalHinge.occurs,addAt,addAt,Set.image_image,Set.image_image]
  simp only [turn_view,f,add_assoc,pendantAt]

theorem outline (e : a.act w = v) (o : V2) (d δ : ℝ) (q : Pull) (i : Part) :
    (place o v a q i).view '' Lock.Plate.corners (rim d δ w i) =
      addAt o (flat d δ v q i) := by
  cases i
  · exact stick_image e o
  · exact cap_image _ _ _ _
  simp only [place,rim,Brace.jaw_corners,flat,addAt,Set.image_image,shift_view,add_assoc]

theorem root (o v : V2) (a : Turn) (p : Opens q) :
    (place o v a q (.face false true)).view 0 = o ∧ (place o v a q .bar).view 0 = o := by
  simp [place,jawAt,p.base,PhysicalHinge.shift,turn,show ((0,0):V2) = 0 by rfl]

theorem end_pin (e : a.act w = v) (o : V2) (q : Pull) :
    (place o v a q .bar).view w = o+v ∧ (place o v a q .top).view 0 = o+v := by
  simp only [place,turn_view,e]
  simp [Turn.act,show ((0,0):V2) = 0 by rfl]

theorem entrance (o v : V2) (a : Turn) (q : Pull) (up b : Bool) :
    (place o v a q (.face up b)).view (Jaw.rear b) =
      o + jawAt v q up b + Jaw.rear b := shift_view _ _

theorem pin_corners (d δ : ℝ) (w : V2) :
    (0:V2) ∈ Lock.Plate.corners (rim d δ w .bar) ∧
    w ∈ Lock.Plate.corners (rim d δ w .bar) ∧
    (0:V2) ∈ Lock.Plate.corners (rim d δ w .top) ∧
    ∀ up b, (0:V2) ∈ Lock.Plate.corners (rim d δ w (.face up b)) ∧
      Jaw.rear b ∈ Lock.Plate.corners (rim d δ w (.face up b)) := by
  refine ⟨(Beam.point w).1,(Beam.point w).2.1,(Beam.hat_pins d δ).1,?_⟩
  intro up b
  rw [rim,Brace.jaw_corners]
  exact ⟨(Jaw.pins _ _ _ _).2.1,(Jaw.pins _ _ _ _).1⟩

end VertexDecision.Universal.Measure
