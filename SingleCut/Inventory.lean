import SingleCut.Lift
import SingleCut.Mass
import SingleCut.Pairs

namespace SingleCut.Inventory

variable {V ι J : Type}

theorem append (a b : List V) (w : V → Nat) (owns : V → Prop) :
    mass (a ++ b) w owns = mass a w owns + mass b w owns := by
  simp only [mass, List.map_append, List.sum_append]

variable (h : Column.Hardware ι J) (p q : ι × Bool → V) (o : J → V)
variable (w : V → Nat) (scale : Nat)

def items := h.labels.map p ++ h.labels.map q ++ h.items.map o

theorem scaled (hp : ∀ l, w (p l) = scale * h.B)
    (hq : ∀ l, w (q l) = scale * (h.B - h.discount l))
    (ho : ∀ j, w (o j) = scale * h.wt j) :
    ∀ v ∈ items h p q o, scale ∣ w v := by
  intro v mem
  simp only [items, List.mem_append, List.mem_map] at mem
  rcases mem with (⟨l, _, rfl⟩ | ⟨l, _, rfl⟩) | ⟨j, _, rfl⟩
  · exact ⟨_, hp l⟩
  · exact ⟨_, hq l⟩
  · exact ⟨_, ho j⟩

theorem split (hp : ∀ l, w (p l) = scale * h.B)
    (hq : ∀ l, w (q l) = scale * (h.B - h.discount l))
    (ho : ∀ j, w (o j) = scale * h.wt j) (owns : V → Prop) :
    ∃ j : Column.Switches J, mass (items h p q o) w owns =
      scale * (Column.raw h (fun l => owns (p l)) (fun l => owns (q l)) + Column.extra h j) := by
  classical
  refine ⟨fun i => decide (owns (o i)), ?_⟩
  rw [items, append, append, Nat.mul_add]
  congr 1
  · unfold mass Column.raw
    induction h.labels with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, hp, hq, Nat.mul_add] at ih ⊢
      by_cases pa : owns (p a) <;> by_cases qa : owns (q a) <;>
        simp only [pa, qa, ite_true, ite_false, Nat.mul_zero] <;> omega
  · unfold mass Column.extra
    induction h.items with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, ho, Nat.mul_add, decide_eq_true_eq] at ih ⊢
      by_cases oa : owns (o a) <;>
        simp only [oa, ite_true, ite_false, Nat.mul_zero] <;> omega

end SingleCut.Inventory
