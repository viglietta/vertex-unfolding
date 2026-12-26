import VertexDecision.UniversalRoomKey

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

open PhysicalCheck (panel height)
open PhysicalHinge (socket)

def OpenAt {xs : List V2} (P : Profile xs) (x : V2) := Broad P x ∧ P.can x

theorem panel_axis (z : Slot) (i : Fin 8) (b : Bool) : rational2 (panel z i b).v := by
  have g : rational2 (inward z i) := by
    rw [← StationTime.along_eq]
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  cases b
  · exact g
  exact ⟨g.1.neg,g.2.neg⟩

theorem panel_spans (a : Range d (rate u^2)) (i : Fin 8) (t : Build.Test) (b : Bool) :
    Spans (comparisonPlate d (rate u^2) (incline i t) (height u t b)) base := by
  obtain ⟨l,r⟩ := abs_le.mp (Lattice.incline_bound i t)
  obtain ⟨lo,hi⟩ := abs_le.mp (PhysicalCheck.height_ok u t b)
  have sq : (rate u^2)^2 ≤ 1/1000000 := by nlinarith only [a.top,a.low]
  exact comparison_spans a (by linarith) (by linarith) (by linarith) (by linarith)

theorem check_profile (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L) (z : Slot)
    (i : Fin 8) (t : Build.Test) (b : Bool) :
    let r := Device.comparison h large big z i t b
    ∃ P : Profile r.centered, OpenAt P 0 := by
  intro r
  let g := comparisonPlate (1/L) (rate u^2) (incline i t) (height u t b)
  have m : Lock.Plate.corners r.centered = embed (panel z i b) 0 1 '' Set.range g := by
    apply center
    change PhysicalCheck.marks (1/L) u z i t b =
      embed _ (read u (Wire.seat u z i (.check t) (!b) false)) 1 '' _
    rw [PhysicalCheck.rear_pt h]
    exact PhysicalCheck.shape _ _ _ _ _ _
  have a := Device.range large big
  have f := comparison_certified a (Lattice.incline_bound i t) (PhysicalCheck.height_ok u t b)
  have s := panel_spans a i t b
  have c : g 2 = 0 := (comparison_marks _ _ _ _).1
  have l := Sweep.first s (panel z i b) 0
  have q := Sweep.common m f.strict s (panel_axis _ _ _) f.width
  change Leads _ (embed _ _ _ (g 2)) _ at l
  rw [← m,c,zero_embed] at l
  rw [c,zero_embed] at q
  obtain ⟨Y,v,w⟩ := entry (check_data h large big z i t b) q r.zero l
  have own : ∀ x ∈ Lock.Plate.corners r.centered, Sweep.plain 0 x ≤ 36/25 := by
    intro x _
    unfold Sweep.plain
    split <;> norm_num
  exact ⟨⟨_,_,own,Y,v⟩,⟨by norm_num,by simp [Sweep.plain]⟩,Y,v,w⟩

theorem point_shape (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L) (z : Slot) (up b : Bool) :
    Lock.Plate.corners (Device.hinge h large big z (socket up b)).centered =
      embed (Device.vertical up) 0 1 '' Device.body (1/L) (rate u^2) b := by
  apply center
  have e : Device.root u z (socket up b) = Wire.forkPin u z up b := by
    cases up <;> cases b <;> rfl
  change PhysicalHinge.marks _ _ _ _ = embed _ (read u (Device.root u z (socket up b))) 1 '' _
  rw [e]
  exact Device.hinge_shape h _ _ _ _

theorem key_profile (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L) (z : Slot) (up : Bool) :
    let r := Device.hinge h large big z (socket up true)
    ∃ P : Profile r.centered, OpenAt P 0 := by
  intro r
  obtain ⟨f,q⟩ := key_fit (Device.range large big) (up:=up) (point_shape h large big z up true)
  obtain ⟨Y,v,w⟩ := entry (hinge_data h large big z _) f r.zero q
  have own : ∀ x ∈ Lock.Plate.corners r.centered, keyLimit x ≤ 1 := by
    intro x _
    unfold keyLimit
    split <;> norm_num
  exact ⟨⟨_,_,own,Y,v⟩,⟨by norm_num,by simp [keyLimit]⟩,Y,v,w⟩

end VertexDecision.Universal.Room
