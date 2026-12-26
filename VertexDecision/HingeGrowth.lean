import VertexDecision.HingeEncode
import VertexDecision.Growth
import VertexDecision.BinaryFormula

namespace VertexDecision.ETR.Hinge
open Cap.Pins

def lengthBound (s : ℕ) := slots s s + (2*s+6)*totalSize s s + 1

theorem growth {s : ℕ} (hs : 1 ≤ s) :
    Growth s (slots s s) (slots 1 1) 3 ∧
    Growth s (totalSize s s) (totalSize 1 1) 5 ∧
    Growth s (lengthBound s) (lengthBound 1) 6 := by
  let c := Growth.constant s
  have x := Growth.linear s
  have names := (x.mul (x.mul (c 2))).add (x.add (x.mul (x.mul (c 3))) hs) hs
  have vars := names.add (x.mul (x.mul x)) hs
  have clauses := ((((c 18).mul x).mul x).add ((c 2).mul x) hs).add
    ((((c 48).mul x).add (c 25) hs).mul x) hs
  have base := (((clauses.add (c 9) hs).mul x).add (c 1) hs)
  have root := ((((((c 16).mul x).add (c 6) hs).mul x).add (c 4) hs).mul x).add (c 1) hs
  have row := ((((c 10).mul x).add (c 2) hs).mul x).add (c 2) hs
  have signs := ((((((row.mul x).add (c 2) hs).mul x).add (c 2) hs).mul x).add (c 1) hs)
  have total := ((base.add root hs).add signs hs).add (c 2) hs
  exact ⟨vars,total,(vars.add ((((c 2).mul x).add (c 6) hs).mul total) hs).add (c 1) hs⟩

theorem encoded_bound {f v s : ℕ} (u : Indexed f v) (tab : Table (Fin f) (Fin v))
    (c : CoordBound u.coord s) (arity : ∀ i, (u.row i).length ≤ s)
    (hf : f ≤ s) (hv : v ≤ s) (hs : 1 ≤ s) :
    (encoded u tab).quadratic (2*s+4) ∧
    (encoded u tab).size ≤ totalSize 1 1*s^5 ∧
    inputLength (encoded u tab) ≤ lengthBound 1*s^6 := by
  obtain ⟨q,z,l⟩ := encoded_size u tab c arity
  have grow := growth hs
  have t := totalSize_mono hf (le_refl s)
  refine ⟨q,z.trans (t.trans grow.2.1),?_⟩
  exact (Nat.add_le_add (l.trans (Nat.add_le_add (slots_mono hf hv)
    (Nat.mul_le_mul_left _ t))) le_rfl).trans grow.2.2

theorem binary_bound {f v s : ℕ} (u : Indexed f v) (tab : Table (Fin f) (Fin v))
    (c : CoordBound u.coord s) (arity : ∀ i, (u.row i).length ≤ s)
    (hf : f ≤ s) (hv : v ≤ s) (hs : 1 ≤ s) :
    (Binary.sentence (encoded u tab)).length ≤ 9*(lengthBound 1)^2*s^12 := by
  have p := (encoded_bound u tab c arity hf hv hs).2.2
  have m := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left p 2)
  rw [mul_pow,← pow_mul,← mul_assoc] at m
  exact (Binary.sentence_size _).2.trans m

end VertexDecision.ETR.Hinge
