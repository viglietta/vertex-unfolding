import Flare.Layout

namespace Flare.Layout

variable {F : Type} {face : F → V3 → Prop} (L : Layout face)

private theorem polarization2 (p u v : V2) :
    2 * dot2 (u - p) (v - p) = sq2 (u - p) + sq2 (v - p) - sq2 (v - u) := by
  simp only [dot2, sq2, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem polarization3 (p u v : V3) :
    2 * dot3 (u - p) (v - p) = sq3 (u - p) + sq3 (v - p) - sq3 (v - u) := by
  simp only [dot3, sq3, Prod.fst_sub, Prod.snd_sub]
  ring

theorem transfer {f : F} {p u v : V3} {B : ℝ}
    (hp : face f p) (hu : face f u) (hv : face f v) (hw : Wide3 B p u v) :
    Wide B (L.atPt f p) (L.atPt f u) (L.atPt f v) := by
  have d : dot2 (L.atPt f u - L.atPt f p) (L.atPt f v - L.atPt f p) =
      dot3 (u - p) (v - p) := by
    apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
    rw [polarization2, polarization3, L.rigid _ _ _ hu hp, L.rigid _ _ _ hv hp,
      L.rigid _ _ _ hv hu]
  unfold Wide
  dsimp only
  rw [d, sub_sub_sub_cancel_right, L.rigid _ _ _ hu hp, L.rigid _ _ _ hv hp,
    L.rigid _ _ _ hv hu, ← sub_sub_sub_cancel_right v u p]
  exact hw

theorem inside_of_wide {f : F} {p u v : V3} {B : ℝ} {x : V2}
    (hp : face f p) (hu : face f u) (hv : face f v)
    (h : Wide B (L.atPt f p) (L.atPt f u) (L.atPt f v))
    (hx : OpenTriangle (L.atPt f p) (L.atPt f u) (L.atPt f v) x) :
    Inside (face f) (L.atPt f) x := by
  have nn (a : V2) : 0 ≤ sq2 a := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  exact ⟨p, u, v, hp, hu, hv, sub_pos.mp (lt_of_le_of_lt
    (mul_nonneg (sq_nonneg _) (nn _)) h.2.2), hx⟩

end Flare.Layout
