import VertexDecision.UniversalPhysicalHingeTurn
import VertexDecision.UniversalSpliceStencil
import VertexDecision.UniversalFabricChart
import VertexDecision.UniversalDrivePins
import VertexDecision.UniversalFlipSpace

noncomputable section
namespace VertexDecision.Universal.Imprint
open Flare Tilt Branches Ten Ten.World UniversalWrite
open Decor (Seating Rims Weld Sound main)
open scoped Classical
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {F : Type} {D : Board F} {flip : Weld D → Bool} {d : ℕ}
    {r : Rims flip} {a : Sound D} {L : ℚ} {α : ℕ → Turn}

def sign (b : Bool) : ℝ := if b then -1 else 1

theorem product (b c : Bool) : sign (b ^^ c) = sign b * sign c := by
  cases b <;> cases c <;> norm_num [sign]

theorem step (a : Turn) (p x y z : V2) :
    Cell.turn (Ten.forward p false a x) (Ten.forward p false a y) (Ten.forward p false a z) =
      -Cell.turn x y z := by
  let f (x : V2) : V2 := (x.1-p.1,p.2-x.2)
  have e := a.oriented 0 (f x) (f y) (f z)
  simp [Turn.move] at e
  change Cell.turn (a.act (f x)) (a.act (f y)) (a.act (f z)) = _
  rw [Cell.turn,e]
  simp [Cell.turn,f,Plane.det]
  ring

theorem push (m i k : ℕ) (s : ℝ) (α : ℕ → Turn) (x y z : V2) :
    let f := Opening.push s m α i k
    Cell.turn (f x) (f y) (f z) = (-1:ℝ)^k * Cell.turn x y z := by
  induction k with
  | zero => simp [Opening.push]
  | succ k ih =>
    simp only [Opening.push,Opening.step,Function.comp_apply,step,pow_succ] at *
    rw [ih]
    ring

def localBit (d : ℕ) (j : Bool) (i : ℕ) := j ^^ decide ((d+3-i)%2 = 1)

theorem sign_parity (i : ℕ) : sign (decide (i%2 = 1)) = (-1:ℝ)^i := by
  rw [show (-1:ℝ)^i = (-1:ℝ)^(i%2) by
    calc
      _ = (-1:ℝ)^(i%2+2*(i/2)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul]; norm_num]
  rcases show i % 2 = 0 ∨ i % 2 = 1 by omega with h|h <;> norm_num [h,sign]

theorem local_turn (m i : ℕ) (j : Bool) (s : ℝ) (α : ℕ → Turn) (x y z : V2) :
    let f := Opening.layout m s α false j i
    Cell.turn (f x) (f y) (f z) = sign (localBit m j i) * Cell.turn x y z := by
  have eq (x y z : V2) :
      Cell.turn (Opening.place s j x) (Opening.place s j y) (Opening.place s j z) =
        sign j * Cell.turn x y z := by
    cases j <;> simp [Cell.turn,Opening.place,World.chart,World.mirror,Narrow.signX,
      Plane.det,sign]
    ring
  simp only [Opening.layout,Opening.side,Bool.false_eq_true,ite_false,id_eq,
    Opening.move,Function.comp_apply,eq,Opening.draw,push,localBit,product,sign_parity,mul_assoc]

end VertexDecision.Universal.Imprint
