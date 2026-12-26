import VertexDecision.HingeEncode
import VertexDecision.BinaryModels

namespace VertexDecision.ETR.Hinge

variable {n m k : ℕ} (t : Clause (Fin n) (Fin m))

def numbered := t.rename (index n m)

def encode : Binary.Word := Binary.sentence (numbered t)

theorem decode_encode :
    Binary.parse (encode t) = ⟨slots n m,numbered t⟩ :=
  Binary.input_ok ⟨_,numbered t⟩

theorem encode_sat : Binary.sat (encode t) ↔ ∃ w, t.eval w :=
  (Binary.sentence_sat (numbered t)).trans (t.rename_iff (index n m))

theorem numbered_bounds (h : t.quadratic k) :
    (numbered t).quadratic k ∧ (numbered t).size = t.size ∧
    RealSystem.Circuit.mass (numbered t) ≤ (k+2)*t.size := by
  obtain ⟨size,quad⟩ := t.preserve (index n m) k
  exact ⟨quad.mpr h,size,(mass_size (quad.mpr h)).trans_eq (congrArg ((k+2)*·) size)⟩

theorem numbered_length (h : t.quadratic k) :
    inputLength (numbered t) ≤ slots n m + (k+2)*t.size + 1 := by
  rw [inputLength,RealSystem.Circuit.length,Fintype.card_fin]
  exact Nat.add_le_add (Nat.add_le_add le_rfl (numbered_bounds t h).2.2) le_rfl

theorem encode_length (h : t.quadratic k) :
    (encode t).length ≤ 9*(slots n m + (k+2)*t.size + 1)^2 :=
  (Binary.sentence_size (numbered t)).2.trans
    (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left (numbered_length t h) 2))

theorem encode_linear (h : t.quadratic k) :
    (encode t).length ≤ slots n m + 1 + (2*slots n m+6)*((k+2)*t.size) := by
  rw [encode,Binary.sentence,List.length_append,Binary.unary,List.length_append,
    List.length_replicate,List.length_singleton]
  exact Nat.add_le_add le_rfl ((Binary.body_size (numbered t)).2.trans
    (Nat.mul_le_mul_left _ (numbered_bounds t h).2.2))

end VertexDecision.ETR.Hinge
