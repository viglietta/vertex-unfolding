import SingleCut.Main

namespace Bridge.LoadLimits
open SingleCut

variable {ι : Type} (d : Problem ι)

theorem range (two : 2 ≤ d.labels.length) :
    d.B ≤ d.U ∧ d.U ≤ (d.labels.length + 1) * d.B := by
  have total := Nat.mul_le_mul_right d.B two
  have small := d.room
  have target : d.target < d.B := by unfold Problem.B; omega
  unfold Problem.U
  rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem member_bound {xs : List Nat} {a : Nat} (h : a ∈ xs) : a ≤ xs.sum := by
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem h
  rw [List.sum_append, List.sum_cons]
  omega

theorem ordinary (j : Slots.Item d.cnf) : Slots.weight j ≤ d.B := by
  have part : Slots.weight j ≤ d.Y :=
    member_bound (List.mem_map.mpr ⟨j, Slots.allItems j, rfl⟩)
  have small := d.room
  omega

theorem positive (j : Slots.Item d.cnf) : 0 < Slots.weight j := Slots.weight_pos j

theorem discount (l : ι × Bool) : d.weight l < d.B := by
  have part : d.weight l ≤ d.W :=
    member_bound (List.mem_map.mpr ⟨l, d.label_mem l, rfl⟩)
  have small := d.room
  omega

end Bridge.LoadLimits
