import VertexDecision.Serialization

namespace VertexDecision.Cap.Pins
open scoped Classical
set_option synthInstance.maxSize 16384

theorem use_natural {F V : Type} [Fintype F] [Fintype V] (b : ℕ)
    (h : Fintype.card F + 330489 ≤ 543784*b ∧ Fintype.card V + 185670 ≤ 305505*b) :
    Nat.card F + 330489 ≤ 543784*b ∧ Nat.card V + 185670 ≤ 305505*b := by
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact h

theorem natural_size {U K R : Type} [Fintype U] [Fintype K] [Fintype R]
    (A : Pins U K R) {j : A.Tile} (sel : Nonroot j → Fin 3) {b : ℕ}
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b) :
    Nat.card (A.FinalFaces sel) + 330489 ≤ 543784*b ∧
    Nat.card (A.FinalVertices sel) + 185670 ≤ 305505*b :=
  use_natural b (A.size_of_capacity capacity sel)

end VertexDecision.Cap.Pins
