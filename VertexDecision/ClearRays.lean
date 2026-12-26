import VertexDecision.SlopeBands

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare
open scoped Classical

variable {U K R : Type} {A : Pins U K R} {C N : R → V2} {B : ℚ} [Fintype R]

theorem aim {z : ℝ} {p : R} (good : A.Supports C N B) (e : |z-(guide C N B p:ℝ)| ≤ 1) :
    0 < (N p).1 + (N p).2*z := by
  have a := abs_lt.mp (good.steep p)
  have b := height_big (C := C) (B := B) p
  unfold guide at e
  split at e
  next h =>
    have d := (div_lt_iff₀ h).mp (show -(N p).1/(N p).2 < z by linarith [(abs_le.mp e).1])
    linarith
  next h =>
    have k := lt_of_le_of_ne (not_lt.mp h) (good.heights p)
    rw [Rat.cast_neg] at e
    have d := (lt_div_iff_of_neg k).mp (show z < -(N p).1/(N p).2 by linarith [(abs_le.mp e).2])
    linarith

def blade (C N : R → V2) (B : ℚ) (p : R) : V2 :=
  (2-(height C B p:ℝ), if 0 < (N p).2 then 1 else -1)

theorem blade_front {p : R} {z : ℝ} (e : |z-(guide C N B p:ℝ)| ≤ 1) :
    0 < (blade C N B p).1 + (blade C N B p).2*z := by
  unfold blade
  unfold guide at e
  split_ifs at e ⊢ <;> simp only [abs_le,Rat.cast_neg] at e <;> linarith

theorem blade_back {p q : R} {z : ℝ} (good : A.Supports C N B)
    (less : (C p).1 < (C q).1) (e : |z-(guide C N B q:ℝ)| ≤ 1) :
    0 < (-(blade C N B p)).1 + (-(blade C N B p)).2*z := by
  have u := height_gap (B := B) less
  have a := height_big (C := C) (B := B) q
  have b : (1:ℝ) < B := by exact_mod_cast good.pos
  unfold blade
  unfold guide at e
  split_ifs at e ⊢ <;> simp only [Prod.fst_neg,Prod.snd_neg,abs_le,Rat.cast_neg] at * <;> linarith

theorem slope_pos {v n : V2} (dx : 0 < v.1)
    (h : 0 < n.1 + n.2 * slope v) : 0 < dot2 n v := by
  have g := mul_pos h dx
  rw [add_mul,mul_assoc,slope,div_mul_cancel₀ _ dx.ne'] at g
  exact g

theorem blade_cuts {p q : R} (good : A.Supports C N B) (less : (C p).1 < (C q).1) :
    dot2 (blade C N B p) (C q - C p) < 0 := by
  have u := height_big (C := C) (B := B) p
  have a := abs_lt.mp (good.chords q p)
  have b : 0 < dot2 (-(blade C N B p)) (C q-C p) := by
    apply slope_pos (sub_pos.mpr less)
    simp only [blade,Prod.fst_neg,Prod.snd_neg]
    split <;> linarith
  rwa [show dot2 (-(blade C N B p)) (C q-C p) = -dot2 (blade C N B p) (C q-C p) by
    simp [dot2,add_comm],neg_pos] at b

end VertexDecision.Cap.Pins
