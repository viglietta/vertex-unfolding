import VertexDecision.CenterCost
import VertexDecision.BlendGrid

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Flare.Plane
open Cell
variable {n : ℕ}

theorem testDepth_cost (i : Fin n) : SmallRat (n+1) (testDepth i).val := by
  have b (m : ℕ) (le : m ≤ n) : |(m:ℤ)+1| ≤ 2^(n+1) := by
    have t : m+1 ≤ 2^(n+1) := (Nat.succ_le_succ le).trans Nat.lt_two_pow_self.le
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast t
  exact ⟨i.val+1,n+1,by positivity,b _ i.isLt.le,b _ le_rfl,by simp [testDepth]⟩

def offsetX {m : ℕ} (n : ℕ) (i : Fin m) := (testDepth i).val * tinyMove (8*n+5)

theorem offsetX_cost {m : ℕ} (i : Fin m) :
    SmallRat (m+1+2*(8*n+5)) (offsetX n i) :=
  (testDepth_cost i).mul ((SmallRat.two.pow _).inv.mono (by omega))

theorem offsetX_pos {m : ℕ} (n : ℕ) (i : Fin m) :
    0 < offsetX n i ∧ offsetX n i < tinyMove (8*n+5) := by
  have z : 0 < tinyMove (8*n+5) := by unfold tinyMove; positivity
  exact ⟨mul_pos (testDepth i).lo z,mul_lt_of_lt_one_left z (testDepth i).hi⟩

theorem offsetX_lt {a b : ℝ} (x : SmallRat n a) (y : SmallRat n b)
    (e : a < b) {m : ℕ} (i : Fin m) : a + offsetX n i < b := by
  have l := (offsetX_pos n i).2
  have z : tinyMove (8*n+5) ≤ (2^(n+n+1):ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  exact (add_lt_add_right (l.trans_le z) a).trans_le (x.gap_lt y e)

theorem offsetX_avoid {a b : ℝ} (x : SmallRat n a) (y : SmallRat n b)
    {m : ℕ} (i : Fin m) : a + offsetX n i ≠ b := by
  rcases lt_or_ge a b with h|h
  · exact (offsetX_lt x y h i).ne
  exact (h.trans_lt (lt_add_of_pos_right _ (offsetX_pos n i).1)).ne'

theorem offsetX_inj {a b : ℝ} (x : SmallRat n a) (y : SmallRat n b)
    {m : ℕ} (i j : Fin m) (e : a + offsetX n i = b + offsetX n j) : i = j := by
  rcases lt_trichotomy a b with h|h|h
  · exact ((offsetX_lt x y h i).trans (lt_add_of_pos_right _ (offsetX_pos n j).1)).ne e |>.elim
  · subst b
    have z : 0 < tinyMove (8*n+5) := by unfold tinyMove; positivity
    exact testDepth_injective (mul_right_cancel₀ z.ne' (add_left_cancel e))
  exact ((offsetX_lt y x h j).trans (lt_add_of_pos_right _ (offsetX_pos n i).1)).ne e.symm |>.elim

end VertexDecision.Cap.Patch
