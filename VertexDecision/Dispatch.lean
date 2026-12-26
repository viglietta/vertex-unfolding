import VertexDecision.Ports

namespace VertexDecision
open Trace

namespace Array.Task

def slot : Task → Slot
  | .unit i => .across i 0
  | .diagonal i j | .bar i j _ => .diagonal i j
  | .sum i j => .upper i j

def Allowed (n : ℕ) : Task → Prop
  | .unit _ | .sum _ _ => True
  | .diagonal i j => i < n ∨ j < n ∨ (j = i+1 ∧ (i-n)%3 = 0)
  | .bar i j b => n ≤ i ∧ n ≤ j ∧
      (if b then j = i+2 ∧ (i-n)%3 = 0 else j = i+1 ∧ (i-n)%3 = 1)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {a b : Task}

theorem allowed (h : a ∈ schedule Q) : Allowed n a := by
  obtain ⟨j,u⟩ := (scheduled Q _).mp h
  generalize Q j = q at u
  cases q <;> simp [Equation.tasks] at u
  · subst a; trivial
  · rcases u with rfl|rfl|rfl|rfl <;> simp [Allowed]
  · rcases u with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Allowed] <;> omega

theorem same (ha : Allowed n a) (hb : Allowed n b) (h : a.slot = b.slot) : a = b := by
  cases a <;> cases b <;> simp only [slot,Slot.diagonal.injEq,Slot.across.injEq,
    Slot.upper.injEq,reduceCtorEq] at h
  all_goals obtain ⟨p,q⟩ := h; subst_vars
  all_goals simp_all [Allowed]
  all_goals split_ifs at * <;> simp_all <;> omega

theorem unique (ha : a ∈ schedule Q) (hb : b ∈ schedule Q) (h : a.slot.bay = b.slot.bay) :
    a = b := same (allowed ha) (allowed hb) (Slot.distinct h)

def choose (Q : Fin m → Equation (Fin n)) (s : Slot) :=
  (schedule Q).find? (fun t => decide (t.slot = s))

theorem get (ha : a ∈ schedule Q) : choose Q a.slot = some a := by
  generalize e : choose Q a.slot = res
  unfold choose at e
  cases res with
  | none =>
    have bad := List.find?_eq_none.mp e a ha
    simp at bad
  | some t =>
    have ht := List.mem_of_find?_eq_some e
    have hit : t.slot = a.slot := by simpa using List.find?_some e
    rw [same (allowed ht) (allowed ha) hit]

theorem source {s : Slot} (h : choose Q s = some a) : a ∈ schedule Q ∧ a.slot = s := by
  unfold choose at h
  exact ⟨List.mem_of_find?_eq_some h,by simpa using List.find?_some h⟩

end Array.Task
end VertexDecision
