import VertexDecision.HingeTable
import VertexDecision.OpenBinary
import VertexDecision.RimClasses

noncomputable section
namespace VertexDecision.Binary
open Trace.Build ETR

def linkedUpper (x : Word) := sentence (surface x).hingeFormula

theorem linked_upper_ok {x : Word} (h : valid x) :
    (hasNoncrossing x ↔ sat (linkedUpper x)) ∧
    (linkedUpper x).length ≤ 9*(Hinge.lengthBound 1)^2*x.length^12 := by
  obtain ⟨a,rfl,v⟩ := h
  obtain ⟨e,_,_,l⟩ := Table.hingeFormula_ok v
  rw [linkedUpper,surface_ok,table_opens,sentence_sat]
  refine ⟨e,?_⟩
  have y := l.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (table_length a).1 6))
  have z := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left y 2)
  rw [mul_pow,← pow_mul,← mul_assoc] at z
  exact (sentence_size _).2.trans z

theorem both_rules :
    (∃ (a : Atlas.Data) (h : a.Agrees) (d : Constants), ∀ x,
      Bounds d x (translate h d x) ∧
      (sat x ↔ hasNoncrossing (translate h d x).1)) ∧
    (∀ x, valid x →
      (unfolds x ↔ sat (upper x)) ∧
      (hasNoncrossing x ↔ sat (linkedUpper x)) ∧
      (upper x).length ≤ 9*(Table.upperLength 1)^2*x.length^10 ∧
      (linkedUpper x).length ≤ 9*(Hinge.lengthBound 1)^2*x.length^12) :=
  ⟨noncrossing_hardness,fun _ v =>
    ⟨(upper_ok v).1,(linked_upper_ok v).1,(upper_ok v).2.2,(linked_upper_ok v).2⟩⟩

end VertexDecision.Binary
