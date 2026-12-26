import Flare.Unfolding

namespace VertexDecision
open Relation

variable {F : Type} (J : F → F → Prop)

def Parents (root : F) (r : F → ℝ) :=
  ∀ y, y = root ∨ ∃ x, r x < r y ∧ J x y

private inductive Walk (root : F) : F → ℕ → Prop
  | start : Walk root root 0
  | step {x y n} : Walk root x n → J x y → Walk root y (n+1)

theorem exists_parents (root : F) (paths : ∀ y, ReflTransGen J root y) :
    ∃ r, Parents J root r := by
  classical
  have reach (y : F) : ∃ n, Walk J root y n := by
    induction paths y with
    | refl => exact ⟨0,.start⟩
    | tail _ e ih =>
      obtain ⟨n,w⟩ := ih
      exact ⟨n+1,.step w e⟩
  let d (x : F) := Nat.find (reach x)
  refine ⟨fun x => d x,fun y => ?_⟩
  have found : Walk J root y (d y) := Nat.find_spec (reach y)
  generalize k : d y = n at found ⊢
  cases found with
  | start => exact .inl rfl
  | @step x y n w e =>
    have lt : d x < n + 1 := Nat.lt_succ_of_le (Nat.find_min' (reach x) w)
    exact .inr ⟨x,Nat.cast_lt.mpr (show d x < d y by omega),e⟩

theorem connected_of_parents [Fintype F] {root : F} {r : F → ℝ}
    (sym : ∀ x y, J x y → J y x) (p : Parents J root r) :
    ∀ x y, ReflTransGen J x y := by
  classical
  have fromRoot (y : F) : ReflTransGen J root y := by
    by_contra bad
    let s := Finset.univ.filter fun v => ¬ReflTransGen J root v
    obtain ⟨z,hz,low⟩ := Finset.exists_min_image s r
      (show s.Nonempty from ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩⟩)
    have nz := (Finset.mem_filter.mp hz).2
    rcases p z with rfl|⟨w,lt,e⟩
    · exact nz .refl
    · exact lt.not_ge (low w (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,fun path => nz (path.tail e)⟩))
  have toRoot (x : F) : ReflTransGen J x root := by
    induction fromRoot x with
    | refl => exact .refl
    | tail _ e ih => exact ih.head (sym _ _ e)
  exact fun x y => (toRoot x).trans (fromRoot y)

end VertexDecision
