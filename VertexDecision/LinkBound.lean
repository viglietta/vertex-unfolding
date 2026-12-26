import VertexDecision.SearchAccount

noncomputable section
namespace VertexDecision.Binary
open ETR

def linkedWork (x : Word) :=
  let a := surface x
  surfaceCost x + a.work + a.hingeFormula.size + a.linkWork + (linkedUpper x).length

def linkedBase := 8 + Table.upperSteps 1 + Hinge.totalSize 1 1 +
  Rim.Search.budget 1 + 9*(Hinge.lengthBound 1)^2

theorem degree_twelve {m n j A w : ℕ} (cost : w ≤ A*m^j) (l : m ≤ n+2)
    (d : j ≤ 12) : w ≤ A*(n+2)^12 :=
  cost.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left l _).trans
    (Nat.pow_le_pow_right (by omega) d)))

theorem linked_bound {x : Word} (h : valid x) :
    linkedWork x ≤ linkedBase*(x.length+2)^12 := by
  have cost := (linked_upper_ok h).2
  have w := (upper_ok h).2.1
  have f : surfaceCost x ≤ 8*(x.length+1)^1 := by rw [pow_one]; exact surface_bound x
  obtain ⟨a,rfl,v⟩ := h
  have z : a.size ≤ (table a).length+2 := (table_length a).1.trans (Nat.le_add_right _ _)
  have k := (Table.hingeFormula_ok v).2.2.1
  dsimp only [linkedWork,linkedBase]
  rw [surface_ok,add_mul,add_mul,add_mul,add_mul]
  rw [surface_ok] at w
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (degree_twelve f (by omega) (by decide)) (degree_twelve w (by omega) (by decide)))
    (degree_twelve k z (by decide))) (degree_twelve (Table.linkWork_le v) z (by decide)))
      (degree_twelve cost (by omega) (by decide))

open Trace.Build

theorem reductions :
    (∃ (a : Atlas.Data) (h : a.Agrees) (d : Constants), ∀ x,
      Bounds d x (translate h d x) ∧ (sat x ↔ hasNoncrossing (translate h d x).1)) ∧
    (∀ x, valid x →
      (unfolds x ↔ sat (upper x)) ∧ (hasNoncrossing x ↔ sat (linkedUpper x)) ∧
      reverseWork x ≤ reverseBase*(x.length+2)^10 ∧
      linkedWork x ≤ linkedBase*(x.length+2)^12) :=
  ⟨noncrossing_hardness,fun _ v =>
    ⟨(upper_ok v).1,(linked_upper_ok v).1,reverse_bound v,linked_bound v⟩⟩

end VertexDecision.Binary
