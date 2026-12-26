import VertexDecision.UniversalProngExact

noncomputable section
namespace VertexDecision.Universal.Prong
open Flare Trace.Build Tilt
open Trace hiding pin
open Ten.World (Pose)
open Fabric.Tines (point shape pin outline)
open Lock.Plate (StrictSide)
open scoped Classical
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {T : Pose} {r : ℝ} {L : ℚ} {p q : Pt}

open Ten.Fork (tile vertex Corners)

theorem height {d u v z : ℝ} (h : Corners d u v z) (i : Fin 10) :
    0 ≤ (vertex d u v z i).2 ∧ (vertex d u v z i).2 ≤ 11 := by
  fin_cases i <;> norm_num [vertex] <;>
    repeat' first | constructor! | linarith only [h.pos,h.hi,h.ul,h.uh,h.zl,h.zh]

theorem sideways {d u v z : ℝ} (h : Corners d u v z) (Y : Pose) (b : Bool)
    (left : ∀ i, (Y.view (vertex d u v z (pin (some b)))).1 ≤ (Y.view (vertex d u v z i)).1) :
    11 < |(Y.view (vertex d u v z 6)).1 - (Y.view (vertex d u v z 7)).1| := by
  have sq := Y.dual_sq (1,0)
  norm_num [Pose.dual,sq2,dot2] at sq
  have ma : -1 ≤ Y.u.1 ∧ Y.u.1 ≤ 1 := by constructor <;> nlinarith [sq_nonneg Y.v.1]
  have s := mul_le_mul_of_nonneg_left ma.1 h.pos.le
  have t := mul_le_mul_of_nonneg_left ma.2 h.pos.le
  have v₁ : -(1/10) ≤ Y.v.1 ∧ Y.v.1 ≤ 1/10 := by
    cases b
    · have f := left 4
      have g := left 6
      simp only [Pose.view,Lock.place,vertex,Prod.fst_add,Prod.smul_fst,smul_eq_mul,pin] at f g
      constructor <;> linarith only [h.hi,s,t,f,g]
    have f := left 9
    have g := left 7
    simp only [Pose.view,Lock.place,vertex,Prod.fst_add,Prod.smul_fst,smul_eq_mul,pin] at f g
    constructor <;> linarith only [h.hi,s,t,f,g]
  have u₁ : Y.u.1 ≤ -(9/10) ∨ 9/10 ≤ Y.u.1 := by
    by_contra! e
    nlinarith [mul_pos (sub_pos.mpr e.1) (sub_pos.mpr e.2),
      mul_nonneg (sub_nonneg.mpr v₁.1) (sub_nonneg.mpr v₁.2)]
  simp only [Pose.view,Lock.place,vertex,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
  rw [lt_abs]
  rcases u₁ with k | k
  · right; linarith only [h.hi,k,s,t]
  left; linarith only [h.hi,k,s,t]

theorem transverse (Y : Pose) (i j : Fin 10) (big : 40000 ≤ r) :
    dot2 Y.v (Y.view (tile r i) - Y.view (tile r j)) ≤ 11 := by
  have h (z : V2) : dot2 Y.v (Y.view z) = dot2 Y.v Y.org + z.2 := by
    simpa [Pose.view,embed] using Sweep.directed Y Y.org z
  have c := Ten.Fork.scaled (by linarith : 10000 ≤ r)
  have a : (tile r i).2 ≤ 11 := (height c i).2
  have b : 0 ≤ (tile r j).2 := (height c j).1
  rw [show dot2 Y.v (Y.view (tile r i) - Y.view (tile r j)) =
      dot2 Y.v (Y.view (tile r i)) - dot2 Y.v (Y.view (tile r j)) by
        simp [dot2]; ring,h,h]
  linarith

end VertexDecision.Universal.Prong

