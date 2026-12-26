import VertexDecision.Patch

namespace VertexDecision.Cap.Patch

set_option synthInstance.maxSize 4096

def together (x y : Socket) (k : Row) := x ∈ cycle k ∧ y ∈ cycle k
instance (x y : Socket) (k : Row) : Decidable (together x y k) := by
  unfold together
  infer_instance

def step (k : Row) (x y : Socket) :=
  (x,y) ∈ darts (cycle k) ∨ (y,x) ∈ darts (cycle k)

instance (x y : Socket) (k : Row) : Decidable (step k x y) := by
  unfold step
  infer_instance

set_option maxHeartbeats 1000000 in
theorem adjacent_pieces (k l : Row) (ne : k ≠ l) (x : Socket)
    (a : x ∈ cycle k) (b : x ∈ cycle l) :
    ∃ y, y ∈ cycle k ∧ y ∈ cycle l ∧ step k x y := by
  have test : ∀ i j : Row, i ≠ j → ∀ p : Socket, p ∈ cycle i → p ∈ cycle j →
      ∃ q, q ∈ cycle i ∧ q ∈ cycle j ∧ step i p q := by decide
  exact test k l ne x a b

set_option maxHeartbeats 1000000 in
theorem original_edge : ∀ a b : Fin 3, a ≠ b →
    ∃ i : Row, step i (.inl a) (.inl b) ∧
      ∀ j, together (.inl a) (.inl b) j ↔ j = i := by decide

set_option maxHeartbeats 2000000 in
theorem local_counts {i : Row} {x y : Socket} (h : step i x y) :
    x ≠ y ∧ together x y i ∧
      (((x,y) ∈ perimeter ∨ (y,x) ∈ perimeter) ∧ (∀ j, together x y j ↔ j = i) ∨
        ((x,y) ∉ perimeter ∧ (y,x) ∉ perimeter) ∧
          ∃ k, k ≠ i ∧ step k x y ∧ (∀ j, together x y j ↔ j = i ∨ j = k)) := by
  have test : ∀ k : Row, (darts (cycle k)).all (fun e =>
      decide (e.1 ≠ e.2 ∧ together e.1 e.2 k ∧
        ((e ∈ perimeter ∧ e.swap ∉ perimeter ∧ ∀ j, together e.1 e.2 j ↔ j = k) ∨
         ((e ∉ perimeter ∧ e.swap ∉ perimeter) ∧
          ∃ l, l ≠ k ∧ step l e.1 e.2 ∧ (∀ j, together e.1 e.2 j ↔ j = k ∨ j = l))))) = true := by
    decide
  have localTest := test i
  simp only [List.all_eq_true,decide_eq_true_eq] at localTest
  rcases h with h|h
  · obtain ⟨ne,t,⟨b,_,q⟩|⟨b,q⟩⟩ := localTest (x,y) h
    · exact ⟨ne,t,.inl ⟨.inl b,q⟩⟩
    · exact ⟨ne,t,.inr ⟨b,q⟩⟩
  · obtain ⟨ne,t,⟨b,_,q⟩|⟨b,q⟩⟩ := localTest (y,x) h
    · refine ⟨Ne.symm ne,t.symm,.inl ⟨.inr b,?_⟩⟩
      exact fun j => and_comm.trans (q j)
    · obtain ⟨l,d,s,v⟩ := q
      exact ⟨Ne.symm ne,t.symm,.inr ⟨b.symm,l,d,s.symm,fun j => and_comm.trans (v j)⟩⟩

end VertexDecision.Cap.Patch
