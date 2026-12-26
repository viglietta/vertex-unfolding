import SingleCut.Walk

namespace SingleCut

noncomputable def mass {V : Type} (xs : List V) (w : V → Nat) (owns : V → Prop) : Nat := by
  classical
  exact (xs.map fun v => if owns v then w v else 0).sum

namespace mass
variable {V : Type} {xs : List V} {w : V → Nat} {P Q : V → Prop}

theorem mono (h : ∀ v, P v → Q v) :
    mass xs w P ≤ mass xs w Q := by
  classical
  unfold mass
  induction xs with
  | nil => exact Nat.le_refl _
  | cons v xs ih =>
    simp only [List.map_cons, List.sum_cons]
    apply Nat.add_le_add _ ih
    split
    · next hp => simp [h v hp]
    · exact Nat.zero_le _

theorem gain {v : V} (h : ∀ u, P u → Q u) (hv : v ∈ xs) (p : ¬ P v) (q : Q v) :
    mass xs w P + w v ≤ mass xs w Q := by
  classical
  induction xs with
  | nil => simp at hv
  | cons a xs ih =>
    have m : mass xs w P ≤ mass xs w Q := mono h
    have d : (if P a then w a else 0) ≤ (if Q a then w a else 0) := by
      by_cases ha : P a
      · simp [ha, h a ha]
      · simp [ha]
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv
    · simp only [mass, List.map_cons, List.sum_cons, ite_eq_right p, ite_eq_left q] at m ⊢
      omega
    · specialize ih hv
      simp only [mass, List.map_cons, List.sum_cons] at ih ⊢
      omega

theorem gain_two {u v : V} (h : ∀ a, P a → Q a) (hu : u ∈ xs) (hv : v ∈ xs)
    (ne : u ≠ v) (pu : ¬ P u) (pv : ¬ P v) (qu : Q u) (qv : Q v) :
    mass xs w P + w u + w v ≤ mass xs w Q := by
  let M (x : V) := P x ∨ x = u
  have a : mass xs w P + w u ≤ mass xs w M :=
    gain (fun _ hx => Or.inl hx) hu pu (Or.inr rfl)
  have b : mass xs w M + w v ≤ mass xs w Q := by
    apply gain _ hv _ qv
    · intro x hx
      rcases hx with hx | rfl
      · exact h x hx
      · exact qu
    · exact fun x => x.elim pv (fun e => ne e.symm)
  exact Nat.le_trans (Nat.add_le_add_right a _) b

end mass
end SingleCut
