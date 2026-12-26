import VertexDecision.StripBuildFormula
import VertexDecision.StripBuildOrder
import VertexDecision.PolynomialOutput

noncomputable section
namespace VertexDecision
open Cap Trace.Build
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 550000

theorem strip_polynomial_output :
    ∃ c : ℕ, ∀ {V : Type} [Fintype V] [RealSystem.Enumeration V] (t : ETR.Formula V),
      let s := inputLength t
      ∃ P : Instance, P.stripBound ∧
        Fintype.card P.F + Fintype.card P.N ≤ c*s^2 ∧
        ETR.CoordBound P.coord (c*s^44) ∧
        ((∃ x, t.eval x) ↔ P.unfolds) := by
  obtain ⟨n,k⟩ := priced_formula fixed_tiny fixed_exact
  let a := 849289 * area 1
  let b := Pins.finalBits n 1 * area 1 ^ 22
  refine ⟨a+b,?_⟩
  intro V _ _ t s
  obtain ⟨_,_,data⟩ := k t
  obtain ⟨P,q,⟨f,v⟩,m,e⟩ := data.strip_encode (count_by_length t)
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
