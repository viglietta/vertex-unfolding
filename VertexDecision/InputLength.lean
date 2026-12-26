import VertexDecision.SizedRealization
import VertexDecision.TotalCost
import VertexDecision.GridCapacity

noncomputable section
namespace VertexDecision
open Flare Cap RealSystem Lock Lock.Plate
open scoped Classical
set_option synthInstance.maxSize 16384

def inputLength {V : Type} [Fintype V] (t : ETR.Formula V) := Circuit.length t + 1

namespace Trace.Build
open VertexDecision.Array

def area (s : ℕ) := panelBudget (416+295*(12*s+1))

theorem count_by_length {V : Type} [Fintype V] [Enumeration V] (t : ETR.Formula V) :
    let Q := (Reduction.generate t).equations
    let p := area (inputLength t)
    Fintype.card (skeleton Q (Scale.fourth fixed_tiny.1 fixed_tiny.sm)).Panels + 3 ≤ 4*p ∧
    Fintype.card (machine Q fixed_tiny).Flag + 27 ≤ 45*p := by
  have c := machine_count (Reduction.generate t).equations fixed_tiny
  have z : (Reduction.generate t).side ≤ 416+295*(12*inputLength t+1) := by
    exact (Circuit.linear_size t).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 295
      (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (Nat.le_succ _)) 1)) _)
  have a : panelBudget (Reduction.generate t).side ≤ area (inputLength t) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right z 1) 2)
  exact ⟨c.1.trans (Nat.mul_le_mul_left 4 a),c.2.trans (Nat.mul_le_mul_left 45 a)⟩

end Trace.Build

open Trace.Build

theorem by_input_length :
    ∃ n : ℕ, ∀ {V : Type} [Fintype V] [Enumeration V] (t : ETR.Formula V),
      let b := area (inputLength t)
      ∃ P : Instance, P.restricted ∧ P.small b ∧ ETR.CoordBound P.coord (Pins.finalBits n b) ∧
        ((∃ x, t.eval x) ↔ P.unfolds) := by
  obtain ⟨n,f⟩ := priced_formula fixed_tiny fixed_exact
  refine ⟨n,?_⟩
  intro V _ _ t
  obtain ⟨_,_,data⟩ := f t
  exact data.encode (count_by_length t)

end VertexDecision
