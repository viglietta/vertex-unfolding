import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

namespace Flare

abbrev V2 := ℝ × ℝ

def dot2 (u v : V2) : ℝ := u.1 * v.1 + u.2 * v.2
def sq2 (u : V2) : ℝ := dot2 u u

def Wide (B : ℝ) (p u v : V2) : Prop :=
  let a := u - p
  let b := v - p
  dot2 a b < 0 ∧
  49 * (sq2 a * sq2 b) < 64 * (dot2 a b)^2 ∧
  (100 * B)^2 * sq2 (b - a) < sq2 a * sq2 b - (dot2 a b)^2

def OpenTriangle (p u v x : V2) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b < 1 ∧ x = p + a • (u - p) + b • (v - p)

end Flare
