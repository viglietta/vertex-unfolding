import VertexDecision.UniversalPhysicalHingeRim

noncomputable section
namespace VertexDecision.Universal.PhysicalHinge
open Flare Trace Trace.Build
open VertexDecision.Universal.Lattice (Member rate read unit)
open Ten Ten.Contact Ten.End
open Lock

variable {d δ s h : ℝ} {p b o l r : V2} {u : ℤ}

open Branches
open Ten.World (Pose)

open VertexDecision.Array (Equation)

def plate (d : ℝ) (u : ℤ) (z : Slot) (i : Member) :=
  rim d (rate u) (firstTip (rate u) z) i

def marks (d : ℝ) (u : ℤ) (z : Slot) (i : Member) := Lock.Plate.corners (plate d u z i)

theorem actual (d : ℝ) (u : ℤ) (z : Slot) (i : Member) :
    marks d u z i = sheet d (width (rate u)) u z i :=
  material d _ _ _

structure Installed (d : ℝ) (u : ℤ) (z : Slot) (l r : V2) (Z : Member → Pose) : Prop where
  poses : ∃ c, Layout d (rate u) (width (rate u)) (firstTip (rate u) z) l r c Z
  perimeter : ∀ i, Lock.Plate.Perimeter (plate d u z i)
  size : ∀ i, (plate d u z i).length ≤ 9
  stock : ∀ pos : 0 < u, ∀ i : Member, ∀ w ∈ Wire.stock u pos z 3 .hinge i,
    read u w ∈ convexHull ℝ (marks d u z i)
  receivers : ∀ up k, read u (Wire.forkPin u z up k) ∈ marks d u z (socket up k)
  joints : ∀ e ∈ (block u z).pins,
    read u e.left ∈ marks d u z e.src ∧ read u e.right ∈ marks d u z e.dst ∧
    (Z e.src).view (read u e.left) = (Z e.dst).view (read u e.right)
  exact : ∀ i j, i ≠ j → ∀ x,
    x ∈ convexHull ℝ ((Z i).view '' marks d u z i) ∩ convexHull ℝ ((Z j).view '' marks d u z j) ↔
      ∃ e ∈ (block u z).pins,
        ((e.src = i ∧ e.dst = j) ∨ (e.src = j ∧ e.dst = i)) ∧ (Z e.src).view (read u e.left) = x

theorem install (hu : 10^9 ≤ u) (a : Range d (rate u^2)) (z : Slot)
    (g : Slide.Near (rate u^2/100) (r-l)) :
    ∃ Z, Installed d u z l r Z := by
  have pos := Lattice.positive hu
  have t := Lattice.tiny hu
  have sm : |width (rate u)| ≤ 1/10 := by
    rw [width,abs_of_nonneg (sq_nonneg _)]
    exact t.tolerance.2.2.2.trans (by norm_num)
  obtain ⟨c,Z,v⟩ := strict_placement a t.1 sm (firstTip (rate u) z) g
  refine ⟨Z,⟨c,v⟩,rich a t _,?_,?_,?_,?_,?_⟩
  · intro i
    rw [plate,count]
    cases i <;> decide
  · intro f i w hw
    rw [actual]
    exact controls hu a z f i w hw
  · intro up k
    rw [actual]
    exact receiver pos z up k
  · intro e he
    rw [actual,actual]
    obtain ⟨x,y⟩ := pin_corner (d:=d) (h:=width (rate u)) pos z e he
    exact ⟨x,y,v.joins pos e he⟩
  intro i j ne x
  rw [actual,actual]
  exact v.contact pos i j ne x

theorem station {m n : ℕ} {Q : Fin m → Equation (Fin n)} {L : ℝ}
    (hu : 10^9 ≤ u) (big : 40000 ≤ L) (D : Design Q (rate u))
    (k : Lattice.Address Q) (e : k.val.dev = .hinge) :
    let z := k.val.port.slot
    ∃ Z, Installed (1/L) u z (D.pos z.left) (D.pos z.right) Z := by
  have a := k.val.assigned.trans (congrArg some e)
  rw [Distance.hinge_index k e] at a
  have t := Lattice.tiny hu
  have v := params (show 10000 ≤ L by linarith) t.1 (t.2.trans (by norm_num))
  exact install hu v _ (D.pinBay k.val.use a).1

end VertexDecision.Universal.PhysicalHinge
