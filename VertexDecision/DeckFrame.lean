import VertexDecision.UpperOverlay
import VertexDecision.LocalScreen

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Plane Separation

variable (p : Pattern) {a b c : V3} {z : ℝ}

theorem mix_low {x y : V3} (d : Depth) (hx : x.2.2 < z) (hy : y.2.2 < z) :
    (mix x y d.val).2.2 < z := by
  simp only [mix,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
  linarith only [mul_lt_mul_of_pos_left hx d.rest,mul_lt_mul_of_pos_left hy d.lo]

theorem Pattern.off (turn : Cell.turn (xy a) (xy b) (xy c) ≠ 0)
    (ha : a.2.2 < z) (hb : b.2.2 < z) (hc : c.2.2 < z) :
    (plane a b c).atPt (p.apex a b c z) ≠ 0 := by
  let q := mix (mix a b p.side.val) c p.toward.val
  let l := plane a b c
  have low : q.2.2 < z := mix_low p.toward (mix_low p.side ha hb) hc
  have ne : l.c ≠ 0 := turn
  have zero : l.atPt q = 0 := by
    unfold q l
    rw [mix_eval,mix_eval,plane_left,plane_mid,plane_right]
    ring
  change l.atPt (q.1,q.2.1,z) ≠ 0
  have eq : l.atPt (q.1,q.2.1,z) = l.c*(z-q.2.2) := by
    unfold Flare.Sections.Form.atPt at zero ⊢
    linarith only [zero]
  exact eq.symm ▸ mul_ne_zero ne (sub_pos.mpr low).ne'

def Pattern.mount (turn : Cell.turn (xy a) (xy b) (xy c) ≠ 0)
    (ha : a.2.2 < z) (hb : b.2.2 < z) (hc : c.2.2 < z) : Frame :=
  ⟨a,b,c,p.apex a b c z,p.off turn ha hb hc⟩

theorem Pattern.internal (turn : Cell.turn (xy a) (xy b) (xy c) ≠ 0)
    (ha : a.2.2 < z) (hb : b.2.2 < z) (hc : c.2.2 < z) :
    (p.mount turn ha hb hc).Internal := by
  rcases p.fan z turn with u|v
  · exact Frame.internal_of_fan u
  exact Frame.internal_swap v

theorem Pattern.raised (turn : Cell.turn (xy a) (xy b) (xy c) ≠ 0)
    (ha : a.2.2 < z) (hb : b.2.2 < z) (hc : c.2.2 < z) :
    (p.mount turn ha hb hc).Raised :=
  Frame.raised (x := p.side) (y := p.toward) ha.le hb.le hc.le rfl

end VertexDecision.Cap.Patch

namespace VertexDecision.Cap.Pins
open Flare

theorem nudge_range {n : ℕ} (i : Fin n) {r : ℝ} (p : 0 < r) :
    0 < nudgeHeight i r ∧ nudgeHeight i r < r := by
  unfold nudgeHeight
  have l : (i.val : ℝ) < n := by exact_mod_cast i.isLt
  exact ⟨by positivity,(div_lt_iff₀ (by positivity)).mpr (mul_lt_mul_of_pos_left (by linarith) p)⟩

theorem nudge_injective {n : ℕ} {r : ℝ} (p : 0 < r) (z : ℝ) :
    Function.Injective (fun i : Fin n => z + nudgeHeight i r) := by
  intro i j eq
  have k : (n:ℝ) + 1 ≠ 0 := by positivity
  have l := mul_left_cancel₀ p.ne' (div_left_inj₀ k |>.mp (add_left_cancel eq))
  exact Fin.ext (by exact_mod_cast (add_right_cancel l : (i.val : ℝ) = j.val))

end VertexDecision.Cap.Pins
