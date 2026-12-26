import VertexDecision.UniversalGarageAnchor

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

open Ten.End
open Lock.Plate (hand)

set_option maxHeartbeats 2000000 in
theorem jaw_bounds {d : ℝ} (g : Range d δ) (m : x ∈ Jaw.vertices d δ up b) :
    hand b*x.1 ≤ 3 ∧ |x.2| ≤ 3 := by
  obtain ⟨y,l,rfl⟩ := m
  have p := mul_pos (mul_pos g.bend_pos g.positive)
    (show 0 < 1-τ δ by linarith only [g.tiny])
  have q : H d δ * τ δ * (1 - τ δ) ≤ 1/10000000000000000 * τ δ :=
    (mul_le_of_le_one_right (mul_pos g.bend_pos g.positive).le
      (by linarith only [g.positive])).trans (mul_le_mul_of_nonneg_right g.bend_hi g.positive.le)
  have r := mul_nonneg g.pos.le g.bend_pos.le
  have s := mul_le_mul_of_nonneg_left g.bend_hi g.pos.le
  cases up
  · change y ∈ Set.range (Jaw.outline d δ b) at l
    obtain ⟨i,rfl⟩ := l
    cases b <;> fin_cases i <;>
      norm_num [Jaw.toBoard,hand,Jaw.outline,Jaw.lower,Jaw.lip,Jaw.rise,shape,Ten.End.expand,jawR,jawL,
        Ten.End.front,lowerR,lowerL,frac,bend,Fin.reduceFinMk,Fin.reduceAdd,abs_le] <;>
      repeat' first | apply And.intro |
        linarith only [g.pos,g.small,g.bend_hi,g.bend_pos,g.tiny,g.positive,p,q,r,s]
  change y ∈ Set.range (Jaw.upper d δ b) at l
  obtain ⟨i,rfl⟩ := l
  cases b <;> fin_cases i <;>
    norm_num [Jaw.toBoard,hand,Jaw.upper,upperR,upperL,shape,Ten.End.expand,jawR,jawL,
      Ten.End.front,pointed,frac,bend,Fin.reduceFinMk,Fin.reduceAdd,abs_le] <;>
    repeat' first | apply And.intro | linarith only [g.pos,g.small,g.bend_hi,g.bend_pos,r,s]

theorem jaw_envelope {d : ℝ} (g : Range d δ) (m : x ∈ convexHull ℝ (Jaw.vertices d δ up b)) :
    0 ≤ hand b*x.1 ∧ hand b*x.1 ≤ 3 ∧ -3 ≤ x.2 ∧ x.2 ≤ 3 := by
  have f : 0 ≤ hand b*x.1 := by
    cases up
    · exact (Measure.lower_hull g m).1
    exact (Measure.upper_hull g m).1
  have k : dot2 (hand b,0) x ≤ 3 := hull_bound (fun y a => by
    simpa [dot2] using (jaw_bounds g a).1) m
  simp only [dot2,zero_mul,add_zero] at k
  exact ⟨f,k,hull_depth (fun _ e => (abs_le.mp (jaw_bounds g e).2).1) m,
    hull_heights (fun _ e => (abs_le.mp (jaw_bounds g e).2).2) m⟩

theorem jaw_inside {d : ℝ} (g : Range d δ)
    (m : x ∈ convexHull ℝ (Measure.addAt c (Jaw.vertices d δ up b))) :
    Inside (frame up (.arm b 17)) c x := by
  have p := jaw_envelope g (Measure.moved m)
  cases b <;> norm_num [Inside,frame,Garage.front,hand] at p ⊢ <;>
    repeat' first | apply And.intro | linarith only [p]

theorem jaw_panel (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) (up b : Bool) :
    Measure.addAt (Drive.offset D j up) (Awning.corners (Measure.chosen j h large big (.face up b))) =
      Measure.addAt (center D j up) (Jaw.vertices (1/L) (rate u^2) up b) := by
  rw [Measure.face_fit]
  unfold Awning.corners Measure.addAt
  rw [Set.image_image]
  change (fun z => Drive.offset D j up + (z - Jaw.offset (Bar.scale (u^4)) (j.pos u) up)) ''
    Lock.Plate.corners (Brace.jaw (1/L) (rate u^2) up b) = _
  rw [Brace.jaw_corners]
  have eq : Jaw.offset (Bar.scale (u^4)) (j.pos u) up = -read u (j.hub u up) := rfl
  simp only [eq,sub_neg_eq_add,center]
  apply Set.image_congr
  intro z _
  abel

theorem jaw_roof (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (j : Job Q) (up b : Bool) :
    Awning.RoofAt Beam.finalSense L (j.tile h up (.arm b 17))
      (Measure.chosen j h large big (.face up b)) := by
  rw [Measure.face_fit]
  intro k x g z
  obtain ⟨rfl,rfl⟩ := j.jaw_arrival g z
  have eq : Job.axes h _ z (Beam.finalSense (j.tile h up (.arm b 16))) (j.pin u up (.arm b 17)) =
      Brace.lip b := by
    rw [(Beam.ready j).2 up b]
    have d := j.in_axes h up true (.arm b 17) (by nofun) rfl
    exact d.trans (by cases up <;> cases b <;> rfl)
  have atp : atCorner (Jaw.offset (Bar.scale (u^4)) (j.pos u) up) (unit u)⁻¹
      (j.pin u up (.arm b 17)) = Jaw.rear b := by
    have w : SocketBlock.post up (.arm b 17) = Bar.joint (.arm b 17) := by
      cases up <;> cases b <;> decide
    unfold Job.pin Brace.atPin Fabric.Tines.rackPoint Job.hub
    rw [w]
    exact Jaw.location (SocketBlock.scale_pos (show 0 < u^4 from pow_pos h _)) (j.pos u) up _
  change Ten.Opening.Roof L (embed (Job.axes h _ z (Beam.finalSense (j.tile h up (.arm b 16)))
    (j.pin u up (.arm b 17))) (atCorner (Jaw.offset (Bar.scale (u^4)) (j.pos u) up) (unit u)⁻¹
      (j.pin u up (.arm b 17))) (Fabric.factor L) ⁻¹' Lock.Plate.corners (Brace.jaw _ _ up b))
  rw [eq,atp,Brace.jaw_corners]
  exact (Brace.lip_cover (by exact_mod_cast big : 40000 ≤ (L:ℝ))
    (Device.range large big) (Beam.tiny large) up b).roof

end VertexDecision.Universal.Garage

