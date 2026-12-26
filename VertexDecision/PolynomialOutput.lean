import VertexDecision.Growth
import VertexDecision.InputLength

noncomputable section
namespace VertexDecision
open Cap Trace.Build
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 550000

theorem area_growth {s : ℕ} (p : 1 ≤ s) : area s ≤ area 1*s^2 := by
  have v := Pins.Growth.linear s
  have a := Pins.Growth.constant s
  have h := (a 416).add ((a 295).mul (((a 12).mul v).add (a 1) p)) p
  exact (a 2592004992).mul ((h.add (a 1) p).pow 2)

theorem bits_growth (n : ℕ) {s : ℕ} (p : 1 ≤ s) :
    Pins.finalBits n (area s) ≤ (Pins.finalBits n 1*area 1^22)*s^44 := by
  have k : 1 ≤ area s := by apply Nat.succ_le_of_lt; unfold area panelBudget; positivity
  have z := Pins.Growth.bound k n
  unfold Pins.Growth at z
  apply z.trans
  have e := Nat.mul_le_mul_left (Pins.finalBits n 1) (Nat.pow_le_pow_left (area_growth p) 22)
  rw [mul_pow,← pow_mul,← mul_assoc] at e
  exact e

theorem polynomial_output :
    ∃ c : ℕ, ∀ {V : Type} [Fintype V] [RealSystem.Enumeration V] (t : ETR.Formula V),
      let s := inputLength t
      ∃ P : Instance, P.restricted ∧
        Fintype.card P.F + Fintype.card P.N ≤ c*s^2 ∧
        ETR.CoordBound P.coord (c*s^44) ∧
        ((∃ x, t.eval x) ↔ P.unfolds) := by
  obtain ⟨n,k⟩ := by_input_length
  let a := 849289 * area 1
  let b := Pins.finalBits n 1 * area 1 ^ 22
  refine ⟨a+b,?_⟩
  intro V _ _ t s
  obtain ⟨P,q,⟨f,v⟩,m,e⟩ := k t
  have p : 1 ≤ s := Nat.succ_pos _
  refine ⟨P,q,?_,m.mono ((bits_growth n p).trans (Nat.mul_le_mul_right _ (Nat.le_add_left b a))),e⟩
  have g : Fintype.card P.F + Fintype.card P.N ≤ 849289*area s := by
    change Fintype.card P.F + 330489 ≤ 543784*area s at f
    change Fintype.card P.N + 185670 ≤ 305505*area s at v
    omega
  have w := Nat.mul_le_mul_left 849289 (area_growth p)
  rw [← mul_assoc] at w
  exact (g.trans w).trans (Nat.mul_le_mul_right _ (Nat.le_add_right a b))

end VertexDecision
