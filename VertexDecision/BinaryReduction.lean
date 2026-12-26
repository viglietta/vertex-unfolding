import VertexDecision.BinaryModels
import VertexDecision.DecisionBounds

noncomputable section
namespace VertexDecision.Binary
open Trace.Build
set_option maxHeartbeats 250000

def lower (d : Constants) (x : Word) : Word :=
  table (Trace.Build.run d (parse x).2).1

def lowerWork (d : Constants) (x : Word) :=
  (Trace.Build.run d (parse x).2).2

theorem file_scale {a : Table} {n m k : ℕ} (h : a.size ≤ k*n^46) (x : n ≤ m) :
    (table a).length ≤ (4*k)*m^46 := by
  have y := h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left x _))
  rw [Nat.mul_assoc]
  exact (table_length a).2.trans (Nat.mul_le_mul_left _ y)

theorem lower_ok {d : Constants} (h : Reduces d) (x : Word) :
    restricted (lower d x) ∧ (sat x ↔ unfolds (lower d x)) ∧
    lowerWork d x ≤ timeBase d*(x.length+2)^44 ∧
    (lower d x).length ≤ 4*fileBase d*(x.length+2)^46 := by
  obtain ⟨r,e,_,_,l,c⟩ := h (parse x).2
  have y := input_length x
  unfold lower
  rw [table_unfolds]
  exact ⟨⟨_,rfl,r⟩,(sat_iff x).trans e,c.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left y 44)),file_scale l y⟩

theorem table_hardness :
    ∃ d, ∀ x, restricted (lower d x) ∧ (sat x ↔ unfolds (lower d x)) ∧
      lowerWork d x ≤ timeBase d*(x.length+2)^44 ∧
      (lower d x).length ≤ 4*fileBase d*(x.length+2)^46 := by
  obtain ⟨d,h⟩ := reduction
  exact ⟨d,lower_ok h⟩

end VertexDecision.Binary
