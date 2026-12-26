import Flare.Stretch
import Mathlib.Algebra.Order.Archimedean.Real.Basic

noncomputable section
namespace Flare
open Filter

def ScalarQ (x : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = x
def PointQ (x : V3) : Prop := ScalarQ x.1 ∧ ScalarQ x.2.1 ∧ ScalarQ x.2.2

namespace ScalarQ

theorem zero : ScalarQ 0 := ⟨0, by simp⟩
theorem one : ScalarQ 1 := ⟨1, by simp⟩
theorem two : ScalarQ 2 := ⟨2, by simp⟩
theorem three : ScalarQ 3 := ⟨3, by simp⟩
theorem nat (n : ℕ) : ScalarQ n := ⟨n, by simp⟩

variable {x y : ℝ}

theorem neg (hx : ScalarQ x) : ScalarQ (-x) := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨-a, by simp⟩

theorem add (hx : ScalarQ x) (hy : ScalarQ y) : ScalarQ (x + y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a + b, by simp⟩

theorem sub (hx : ScalarQ x) (hy : ScalarQ y) : ScalarQ (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem mul (hx : ScalarQ x) (hy : ScalarQ y) : ScalarQ (x * y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a * b, by simp⟩

theorem inv (hx : ScalarQ x) : ScalarQ x⁻¹ := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨a⁻¹, by simp⟩

theorem div (hx : ScalarQ x) (hy : ScalarQ y) : ScalarQ (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

theorem pow (hx : ScalarQ x) (k : ℕ) : ScalarQ (x^k) := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨a^k, by simp⟩

end ScalarQ

namespace PointQ

variable {x y : V3}

theorem zero : PointQ 0 := ⟨.zero, .zero, .zero⟩

theorem add (hx : PointQ x) (hy : PointQ y) : PointQ (x + y) :=
  ⟨hx.1.add hy.1, hx.2.1.add hy.2.1, hx.2.2.add hy.2.2⟩

theorem sub (hx : PointQ x) (hy : PointQ y) : PointQ (x - y) :=
  ⟨hx.1.sub hy.1, hx.2.1.sub hy.2.1, hx.2.2.sub hy.2.2⟩

theorem smul {a : ℝ} (ha : ScalarQ a) (hx : PointQ x) : PointQ (a • x) :=
  ⟨ha.mul hx.1, ha.mul hx.2.1, ha.mul hx.2.2⟩

theorem dot (hx : PointQ x) (hy : PointQ y) : ScalarQ (dot3 x y) :=
  ((hx.1.mul hy.1).add (hx.2.1.mul hy.2.1)).add (hx.2.2.mul hy.2.2)

theorem stretch {t : ℝ} (ht : ScalarQ t) (hx : PointQ x) : PointQ (stretch t x) :=
  ⟨hx.1,hx.2.1,ht.mul hx.2.2⟩

end PointQ

theorem rational_eventually {P : ℝ → Prop} (h : ∀ᶠ t : ℝ in atTop, P t) :
    ∃ t, ScalarQ t ∧ P t := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 h
  obtain ⟨n,hn⟩ := exists_nat_gt a
  exact ⟨n,ScalarQ.nat n,ha _ hn.le⟩

end Flare
