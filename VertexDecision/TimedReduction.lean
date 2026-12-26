import VertexDecision.TimedFabrication
import VertexDecision.FrontGrowth
import VertexDecision.UniformOutput

noncomputable section
namespace VertexDecision.Trace.Build
open RealSystem Cap Scan
open scoped Classical
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 180000

variable {V : Type} [Fintype V] [Enumeration V]

def run (d : Constants) (t : ETR.Formula V) : Table × ℕ :=
  let Q := (Reduction.generate t).equations
  let x := front t d
  let y := assembled (boardPins Q) (flagId Q) (armId Q)
    x.1.1 x.1.2.1 x.1.2.2 d.bits (area (inputLength t))
  (y.1,x.2+y.2)

def cost (d : Constants) (b : ℕ) :=
  frontBudget d.signs.card b + assembledCost d.bits b

theorem growth_square {s x y : ℕ} (h : 1 ≤ s) (z : Pins.Growth (area s) x y 22) :
    x ≤ (y * area 1^22)*s^44 := by
  unfold Pins.Growth at z
  apply z.trans
  have e := Nat.mul_le_mul_left y (Nat.pow_le_pow_left (area_growth h) 22)
  rw [mul_pow,← pow_mul,← mul_assoc] at e
  exact e

theorem positive_area (s : ℕ) : 1 ≤ area s := by
  unfold area panelBudget
  exact Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))

theorem small_sum {a b c d u : ℕ} (h : 1 ≤ u)
    (a1 : Pins.Growth u a b 3) (a2 : Pins.Growth u c d 22) :
    Pins.Growth u (a+c) (b+d) 22 := by
  have e := a1.add a2 h
  rw [show max 3 22 = 22 by decide] at e
  exact e

theorem cost_add {s : ℕ} (h : 1 ≤ s) (f g : ℕ → ℕ)
    (a : ∀ {b : ℕ}, 1 ≤ b → Pins.Growth b (f b) (f 1) 3)
    (c : ∀ {b : ℕ}, 1 ≤ b → Pins.Growth b (g b) (g 1) 22) :
    f (area s) + g (area s) ≤ ((f 1 + g 1) * area 1^22)*s^44 :=
  growth_square h (small_sum (positive_area s) (a (positive_area s)) (c (positive_area s)))

theorem cost_growth (d : Constants) {s : ℕ} (h : 1 ≤ s) :
    cost d (area s) ≤ (cost d 1 * area 1^22)*s^44 :=
  cost_add h (frontBudget d.signs.card) (assembledCost d.bits)
    (fun {_} k => front_growth d.signs.card k) (fun {_} k => assembledGrowth k d.bits)

set_option maxHeartbeats 900000 in
theorem timed_exists :
    ∃ d : Constants, ∀ {V : Type} [Fintype V] [Enumeration V] (t : ETR.Formula V),
      let b := area (inputLength t)
      let z := run d t
      z.1.Describes (∃ x, t.eval x) (Pins.finalBits d.bits b) ∧
      z.1.Small b ∧ z.2 ≤ cost d b := by
  obtain ⟨d,ok⟩ := coordinates_ok
  refine ⟨d,?_⟩
  intro V _ _ t b
  have h := assembled_ok (flagId _) (armId _) (ok t) (count_by_length t)
  have c := fabricate_ok (flagId _) (armId _) (ok t) (count_by_length t)
  dsimp only [run]
  rw [(front_ok t d).1,h.1]
  exact ⟨c.1,c.2,Nat.add_le_add (front_ok t d).2 h.2⟩

end VertexDecision.Trace.Build
