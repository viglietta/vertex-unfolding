import Bloom.Motion

namespace Bloom
variable {n : Nat}
structure Tree (n : Nat) where
  parent : Fin n → Fin (n+1)
  path : Fin (n+1) → List (Fin n)
  root : path 0 = []
  step : ∀ i, path i.succ = path (parent i) ++ [i]

namespace Tree
variable (a : Tree n)
theorem visit {P : Fin (n+1) → Prop} (base : P 0)
    (advance : ∀ i, P (a.parent i) → P i.succ) (f : Fin (n+1)) : P f := by
  suffices ∀ k g, (a.path g).length < k → P g from this _ f (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro g
    cases g using Fin.cases with
    | zero => exact fun _ => base
    | succ i =>
      intro h
      rw [a.step,List.length_append] at h
      apply advance
      apply ih
      simp at h
      exact h

theorem splitAt {f : Fin (n+1)} {i : Fin n} (occ : i ∈ a.path f) :
    ∃ t, a.path f = a.path (a.parent i) ++ i :: t := by
  revert occ
  apply a.visit (P:=fun g => i ∈ a.path g → ∃ t, a.path g = a.path (a.parent i) ++ i :: t)
  · simp [a.root]
  intro j ih h
  rw [a.step] at h ⊢
  rcases List.mem_append.mp h with h|h
  · obtain ⟨t,eq⟩ := ih h
    exact ⟨t ++ [j],by simp [eq]⟩
  · have u : i = j := by simpa using h
    exact ⟨[],by subst i; rfl⟩

theorem prior (i : Fin n) : i ∉ a.path (a.parent i) := by
  intro e
  obtain ⟨t,h⟩ := a.splitAt e
  have l := congrArg List.length h
  simp at l

theorem once (f : Fin (n+1)) : (a.path f).Nodup := by
  apply a.visit (P:=fun g => (a.path g).Nodup)
  · simp [a.root]
  intro i ih
  rw [a.step,List.nodup_append]
  exact ⟨ih,by simp,by simp; intro j h e; subst j; exact a.prior i h⟩

theorem split {f : Fin (n+1)} {i : Fin n} (occ : i ∈ a.path f) :
    ∃ t, i ∉ t ∧ a.path f = a.path (a.parent i) ++ i :: t := by
  obtain ⟨t,e⟩ := a.splitAt occ
  have nd := a.once f
  rw [e] at nd
  exact ⟨t,(List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1,e⟩
end Tree

end Bloom
