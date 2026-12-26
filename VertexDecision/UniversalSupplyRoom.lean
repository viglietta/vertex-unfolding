import VertexDecision.UniversalSupplyBand

noncomputable section
namespace VertexDecision.Universal.Supply
open Flare Trace Trace.Build
open VertexDecision.Universal.Lattice (unit rate Member)
open VertexDecision.Universal.Distance (shiftMotion shift_motion Attached)

variable {u : ℤ} {p : XY} {l r : V2}

def head (u : ℤ) (p : XY) (l : V2) := realPt p + unit u • l
def foot (u : ℤ) (p : XY) (r : V2) := realPt (Lattice.second u p) + unit u • r

structure Room (u : ℤ) (l r : V2) : Prop where
  pos : 0 < unit u
  small : 0 < (Lattice.square u:ℝ)
  short : 2*(Lattice.square u:ℝ) ≤ unit u
  half : (Lattice.half u:ℝ) = unit u/2
  rise : 0 ≤ (Lattice.halfRate u:ℝ)
  rear : 0 ≤ (Lattice.reach u:ℝ)
  key : (Lattice.eight u:ℝ) = unit u*8
  rim : (Lattice.twentieth u:ℝ) = unit u/20
  horizontal : |unit u*r.1-unit u*l.1| ≤ (Lattice.square u:ℝ)/100
  vertical : |unit u*r.2-unit u*l.2| ≤ (Lattice.square u:ℝ)/100

theorem room (hu : 10^9 ≤ u) (near : Slide.Near (rate u^2/100) (r-l)) : Room u l r := by
  have h := Lattice.positive hu
  have pos := Lattice.unit_pos h
  have t := Lattice.tiny hu
  have e : (Lattice.square u:ℝ) = unit u * rate u^2 := Lattice.square_ok h
  have a := pow_le_pow_left₀ t.1.le t.2 2
  have b : 2*(Lattice.square u:ℝ) ≤ unit u := by
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left a pos.le]
  have shift {x y : ℝ} (h : |x-y| ≤ rate u^2/100) :
      |unit u*x-unit u*y| ≤ (Lattice.square u:ℝ)/100 := by
    rw [← mul_sub,abs_mul,abs_of_pos pos,e,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h pos.le
  refine ⟨pos,?_,b,?_,?_,?_,Lattice.eight_ok u,?_,shift near.1,shift near.2⟩
  · rw [e]
    exact mul_pos pos (pow_pos t.1 _)
  · rw [show (Lattice.half u:ℝ) = _ from Lattice.half_ok u]
    ring
  · exact (show (Lattice.halfRate u:ℝ) = _ from Lattice.halfRate_ok h).symm ▸
      mul_nonneg pos.le (div_nonneg t.1.le (by norm_num))
  · rw [Lattice.reach,Int.cast_sub,show (Lattice.arm u:ℝ) = _ from Lattice.arm_ok u]
    linarith
  rw [show (Lattice.twentieth u:ℝ) = _ from Lattice.twentieth_ok u]
  ring

theorem elbow (m : Room u l r) (p : XY) : Nonempty (Elbow u (head u p l) (foot u p r)) := by
  refine bent m.small ?_ ?_
  · simpa [head,foot,realPt,Lattice.second] using m.horizontal
  simpa [head,foot,realPt,Lattice.second,sub_eq_add_neg,add_comm,add_left_comm,add_assoc]
    using m.vertical

def mount (j : Elbow u (head u p l) (foot u p r)) : Member → Motion
  | .first => j.first
  | .last => j.last
  | .top | .upperKey => shiftMotion u l
  | .low | .lowerKey => shiftMotion u r

theorem mounted (hu : 0 < u) (j : Elbow u (head u p l) (foot u p r)) :
    Attached u (Member.block u p) (mount j) l r := by
  constructor
  · intro i hi
    simp [Member.block] at hi
    rcases hi with rfl|rfl <;> exact shift_motion hu _
  intro i hi
  simp [Member.block] at hi
  rcases hi with rfl|rfl <;> exact shift_motion hu _

theorem matched (j : Elbow u (head u p l) (foot u p r)) (a : Pin Member)
    (h : a ∈ (Member.block u p).data.pins) :
    (mount j a.src).go (realPt a.left) = (mount j a.dst).go (realPt a.right) := by
  have z : realPt 0 = 0 := by simp [realPt]
  simp [Member.block] at h
  rcases h with rfl|rfl|rfl <;>
    simp only [mount,translate,z,j.headPin,j.leftPin,j.rightPin,j.lowPin] <;> rfl

end VertexDecision.Universal.Supply
