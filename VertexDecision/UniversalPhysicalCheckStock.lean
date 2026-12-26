import VertexDecision.UniversalPhysicalCheckRim

noncomputable section
namespace VertexDecision.Universal.PhysicalCheck
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (rate read unit)
open Ten Ten.Contact Ten.End
open Ten.World (Pose)
open PhysicalHinge (cycle occurs ten shift shift_view Direct shift_direct)
open UniversalWrite (Spread)

variable {d δ s j k ε : ℝ} {p q v w : V2} {u : ℤ} {z : Slot} {i : Fin 8}
    {t : Build.Test} {m n : ℕ} {Q : Fin m → Equation (Fin n)}

def plate (d : ℝ) (u : ℤ) (z : Slot) (i : Fin 8) (t : Build.Test) (b : Bool) :=
  let p := focus z i
  let v := transverseAxis z i
  let w := inward z i
  let j := incline i t
  let k := t.rise (rate u ^ 4)
  if b then outline d (rate u^2) j k (p-k • w) (-v) (-w)
  else outline d (rate u^2) j 0 p v w

def marks (d : ℝ) (u : ℤ) (z : Slot) (i : Fin 8) (t : Build.Test) (b : Bool) :=
  Lock.Plate.corners (plate d u z i t b)

theorem actual (d : ℝ) (u : ℤ) (z : Slot) (i : Fin 8) (t : Build.Test) (b : Bool) :
    marks d u z i t b = Contact.station d u z i t b := by
  cases b <;> simp [marks,plate,corners,Contact.station,pairEnds]

theorem rich (a : Range d (rate u^2)) (z : Slot) (i : Fin 8) (t : Build.Test) (b : Bool) :
    Lock.Plate.Perimeter (plate d u z i t b) := by
  have e := Lattice.incline_bound i t
  cases b
  · exact perimeter a e (by simp; positivity) _ (panel_axes z i)
  exact perimeter a e (Lattice.rise_bound u t) _ (Lock.Plate.axes_neg (panel_axes z i))

theorem count (d : ℝ) (u : ℤ) (z : Slot) (i : Fin 8) (t : Build.Test) (b : Bool) :
    (plate d u z i t b).length = 10 := by
  cases b <;> rfl

theorem controls (hu : 0 < u) (a : Range d (rate u^2)) (z : Slot) (i : Fin 8)
    (t : Build.Test) (b : Bool) (y : XY) (m : y ∈ Wire.stock u hu z i (.check t) b) :
    read u y ∈ convexHull ℝ (marks d u z i t b) := by
  have g : y ∈ (Lattice.panel u z i t).data.corners b := by
    rcases List.mem_append.mp m with g|g
    · exact g
    exact (List.not_mem_nil g).elim
  obtain ⟨x,f,r⟩ := station_keeps hu a b z i t y g
  rw [actual,f.read_eq hu]
  exact r

theorem rear_pt (hu : 0 < u) (z : Slot) (i : Fin 8) (t : Build.Test) (b key : Bool) :
    read u (Wire.seat u z i (.check t) (!b) key) =
      if b then focus z i+(23/8:ℝ) • inward z i else focus z i-(23/8:ℝ) • inward z i := by
  have a := Lattice.focus_ok u z i
  have l := (Lattice.arm_ok u).along (Lattice.side z i)
  rw [Lattice.side_ok] at l
  cases b
  · exact (a.sub l).read_eq hu
  exact (a.add l).read_eq hu

theorem receiver (hu : 0 < u) (z : Slot) (i : Fin 8) (t : Build.Test) (b key : Bool) :
    read u (Wire.seat u z i (.check t) (!b) key) ∈ marks d u z i t b := by
  rw [rear_pt hu,actual]
  cases b
  · simpa [Contact.rear,Contact.station,pairEnds] using
      compare_rear d (rate u^2) (incline i t) 0 (focus z i) (transverseAxis z i) (inward z i)
  have e (x y : V2) (k : ℝ) : rear (x-k • y) (-y) k = x+(23/8:ℝ) • y := by
    rw [Contact.rear,smul_neg,sub_neg_eq_add,add_smul]
    abel
  have v := compare_rear d (rate u^2) (incline i t) (t.rise (rate u ^ 4))
    (focus z i-t.rise (rate u ^ 4) • inward z i) (-(transverseAxis z i)) (-(inward z i))
  rw [e] at v
  exact v

theorem landed (hu : 0 < u) (a : Tap Q) (e : a.dev = .check t) (key : Bool) :
    read u (Wire.landing u a.port a.kind key) ∈ marks d u a.port.slot a.port.num t (!a.left) := by
  rw [Wire.align,e]
  simpa only [Bool.not_not] using receiver (d:=d) hu a.port.slot a.port.num t (!a.left) key

end VertexDecision.Universal.PhysicalCheck
