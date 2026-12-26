import VertexDecision.UniversalRoomPanel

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

open PhysicalHinge (socket)
open Device (vertical)

def tipPin (u : ℤ) (z : Slot) (up : Bool) :=
  if up then Lattice.firstTip u z else Lattice.second u (Lattice.firstTip u z)

def seat (r : Device.Raw u) := atCorner r.origin (unit u)⁻¹

theorem tip_coord (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L) (z : Slot) (up : Bool) :
    seat (Device.hinge h large big z (socket up false)) (tipPin u z up) =
      embed (vertical up) 0 1 (tipPlate (1/L) (rate u^2) 6) := by
  rw [(tether_marks _ _).2.2.2.2.1]
  have t := (Lattice.LR.zero u).xy (Lattice.reach_ok h)
  have p := Lattice.firstTip_ok h z
  have q := Lattice.second_ok h p
  change -read u (Device.root u z (socket up false)) + read u (tipPin u z up) = _
  cases up <;> simp only [tipPin,PhysicalHinge.socket,Device.root,Wire.forkPin,ite_true,ite_false,
    Bool.false_eq_true,(p.add t).read_eq h,(q.sub t).read_eq h,p.read_eq h,q.read_eq h]
  all_goals ext <;> simp [embed,vertical,Lock.E,Lock.N,Lock.place]

theorem tip_fit (a : Range d δ) (e : Lock.Plate.corners xs = embed T 0 1 '' Set.range (tipPlate d δ))
    (v : rational2 T.v) (mark : x = embed T 0 1 (tipPlate d δ 6)) :
    Lens.Fits xs 1 (36/25) (Sweep.endAt 0 x (δ/2)) T.v ∧
    Leads T.v 0 (Lock.Plate.corners xs) ∧ Leads (-T.v) x (Lock.Plate.corners xs) := by
  have k := (tether_marks d δ).2.1
  have st : Strict (tipPlate d δ) := (pointed_strict a).1
  have s : Spans (tipPlate d δ) (Ten.End.link δ) := tether_spans a
  have w : ExceedsWidth (Ten.End.body (tipPlate d δ)) (36/25) := (pointed_width a).1
  refine ⟨Sweep.fits e st s v w (by norm_num) _ (Sweep.end_pos _ _ (by linarith only [a.low])) ?_,?_,?_⟩
  · intro i
    have h := Sweep.special st T 0 i 6 (δ/2) (by linarith only [a.top])
    rw [k,zero_embed,← mark] at h
    have e : i = 6 ∨ i+1 = 6 ↔ i = 5 ∨ i = 6 := by fin_cases i <;> decide
    simpa only [e,Ten.End.link] using h
  · rw [e]
    simpa only [k,zero_embed] using Sweep.first s T 0
  rw [e,mark]
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩ ne
  have n : i ≠ 6 := by rintro rfl; contradiction
  have c : (tipPlate d δ i).2 < (tipPlate d δ 6).2 := tether_top a i n
  have g : ∀ y, dot2 (-T.v) y = -dot2 T.v y := by intro y; simp [dot2]; ring
  rw [g,g,Sweep.directed,Sweep.directed]
  linarith

theorem tip_profile (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L) (z : Slot) (up : Bool) :
    let r := Device.hinge h large big z (socket up false)
    let x := seat r (tipPin u z up)
    ∃ P : Profile r.centered, OpenAt P 0 ∧ P.width = 36/25 ∧ P.limit x = rate u^2/2 ∧ P.can x := by
  intro r x
  have a := Device.range large big
  have e : Lock.Plate.corners r.centered = embed (vertical up) 0 1 '' Set.range (tipPlate (1/L) (rate u^2)) :=
    point_shape h large big z up false
  have f : x = _ := tip_coord h large big z up
  obtain ⟨v,g,j⟩ := tip_fit a e (upright up) f
  have m := hinge_data h large big z (socket up false)
  obtain ⟨Y,i,w⟩ := entry m v r.zero g
  have own : ∀ y ∈ Lock.Plate.corners r.centered, Sweep.endAt 0 x (rate u^2/2) y ≤ 36/25 := by
    intro y _
    unfold Sweep.endAt Sweep.plain
    split_ifs <;> linarith only [a.top]
  have z : x ∈ Lock.Plate.corners r.centered := by
    rw [e,f]
    exact Set.mem_image_of_mem _ (Set.mem_range_self 6)
  refine ⟨⟨_,_,own,Y,i⟩,⟨⟨by norm_num,?_⟩,Y,i,w⟩,rfl,?_,entry m (fits_flip v) z j⟩
  · change Sweep.endAt 0 x (rate u^2/2) 0 ≤ 6/25
    simp only [Sweep.endAt,Sweep.plain,ite_true]
    split <;> linarith only [a.top]
  exact ite_eq_left rfl

end VertexDecision.Universal.Room
