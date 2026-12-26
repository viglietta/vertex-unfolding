import VertexDecision.NarrowPins

noncomputable section
namespace VertexDecision.Narrow
open Flare Branches
open WeakPrecision (cos_le)

def receive (L : ℝ) (flip : Bool) (a b t : Turn) : Prop :=
  (if flip then level (2*L) (11/20/L) (3/20+3/5/L) 0 a t.c t.s
   else level (2*L) (17/20/L) (-9/20) (-9/20) a t.c t.s) ≤ 0 ∧
  level L (11/20/L) 0 0 b t.c (-t.s) ≤ 0

theorem MountedRow.test {a : ℕ → Turn} {r : ℕ → ℝ} {S : ℕ → Set V2} {m : ℕ}
    (h : MountedRow a r S m) : ∀ i, i < m → Separated (tip (a i) (a (i+1))) := by
  intro i k
  obtain ⟨e,f,g⟩ := h.ends i k
  exact tip_separated (h.apart i k) e f g

theorem transmit {a b : ℕ → Turn} {r q : ℕ → ℝ} {S T : ℕ → Set V2} {m : ℕ}
    (left : MountedRow a r S (m+1)) (right : MountedRow b q T (m+1))
    {L : ℝ} (big : 10000 ≤ L) {t : Turn} (coarse : 99/100 ≤ t.c)
    {flip : Bool} (h : receive L flip (a (m+1)) (b (m+1)) t) :
    flip = false ∧ ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
      9 * |(t.c-1)*x + t.s*y| < (1/2 : ℝ) ^ (2 ^ (m+2) : ℕ) := by
  have lp : 0 < L := by linarith
  have eq : L*(11/20/L) = 11/20 := by field_simp
  have lt : 0 ≤ 11/20/L := by positivity
  have ut : 11/20/L ≤ 1/100 := by rw [div_le_iff₀ lp]; linarith
  obtain ⟨l,rh⟩ := h
  cases flip
  case true =>
    have rise : 3/20 ≤ 3/20+3/5/L := le_add_of_nonneg_right (by positivity)
    have top : 3/20+3/5/L ≤ 1/5 := by
      have : 3/5/L ≤ 1/20 := by rw [div_le_iff₀ lp]; linarith
      linarith
    exact (reflection_impossible (mounted_row left) (mounted_row right)
      (by linarith : 10 ≤ L) lt ut eq rise top coarse (cos_le t) l rh).elim
  refine ⟨rfl,fun x y hx hy => ?_⟩
  rcases le_total 0 t.s with sign|sign
  · have u : 17/20/L ≤ 1/100 := by rw [div_le_iff₀ lp]; linarith
    have e : (2*L)*(17/20/L) = 17/10 := by field_simp; ring
    exact joint_entry (mounted_row left).1 left.test
      (by linarith : 10 ≤ 2*L) (by positivity) u
      (by linarith : 1/2 ≤ 2*L*(17/20/L)+(-9/20))
      (by linarith) (by norm_num) (by linarith) sign l hx hy
  let s : Turn := ⟨t.c,-t.s,by simpa only [neg_sq] using t.unit⟩
  have u : 0 ≤ s.s := neg_nonneg.mpr sign
  have v : 0 ≤ s.c := by change 0 ≤ t.c; linarith
  have w := joint_entry (mounted_row right).1 right.test
    (by linarith : 10 ≤ L) lt ut (by linarith : 1/2 ≤ L*(11/20/L)+0)
    (by linarith) le_rfl v u rh hx (show |-y| ≤ 1 by simpa using hy)
  simpa only [s,neg_mul_neg] using w

end VertexDecision.Narrow
