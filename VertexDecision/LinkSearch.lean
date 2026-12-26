import VertexDecision.HingeMembership
import VertexDecision.OpenTable

namespace VertexDecision.Rim.Search
open Relation

variable {X : Type} [DecidableEq X]
  (all : List X) (edge : X → X → Bool) (root : X)

def visit : ℕ → List X
  | 0 => [root]
  | n+1 =>
    let old := visit n
    all.filter fun y => old.contains y || old.any fun x => edge x y

variable {all edge root}

theorem bound (cover : ∀ x, x ∈ all) (n : ℕ) :
    (visit all edge root n).length ≤ all.length := by
  cases n with
  | zero =>
    have e := List.length_pos_of_mem (cover root)
    exact e
  | succ n => exact List.length_filter_le _ _

theorem step (cover : ∀ x, x ∈ all) (y : X) (n : ℕ) :
    y ∈ visit all edge root (n+1) ↔ y ∈ visit all edge root n ∨
      ∃ x ∈ visit all edge root n, edge x y = true := by
  simp only [visit,List.mem_filter,cover,true_and,Bool.or_eq_true,List.contains_iff_mem,
    List.any_eq_true]

theorem reachable (cover : ∀ x, x ∈ all) {n : ℕ} {y : X} (h : y ∈ visit all edge root n) :
    ReflTransGen (fun x z => edge x z = true) root y := by
  induction n generalizing y with
  | zero =>
    have := List.mem_singleton.mp h
    subst y
    exact .refl
  | succ n ih =>
    rcases (step cover _ _).mp h with e|⟨x,t,u⟩
    · exact ih e
    exact (ih t).tail u

theorem progress (cover : ∀ x, x ∈ all) {y : X}
    (h : ReflTransGen (fun x z => edge x z = true) root y) (n : ℕ) :
    y ∈ visit all edge root n ∨ n < (visit all edge root n).toFinset.card := by
  have initial (i : ℕ) : root ∈ visit all edge root i := by
    induction i with
    | zero => simp [visit]
    | succ i ih => exact (step cover _ _).mpr (.inl ih)
  induction n with
  | zero => exact .inr (by simp [visit])
  | succ n ih =>
    rcases ih with e|j
    · exact .inl ((step cover _ _).mpr (.inl e))
    by_cases stable : ∀ z, z ∈ visit all edge root (n+1) → z ∈ visit all edge root n
    · left
      induction h with
      | refl => exact initial _
      | tail _ t a => exact (step cover _ _).mpr (.inr ⟨_,stable _ a,t⟩)
    right
    have u : (visit all edge root n).toFinset ⊂ (visit all edge root (n+1)).toFinset := by
      constructor
      · intro x m
        exact List.mem_toFinset.mpr ((step cover _ _).mpr (.inl (List.mem_toFinset.mp m)))
      · intro sub
        exact stable (fun x g => List.mem_toFinset.mp (sub (List.mem_toFinset.mpr g)))
    exact lt_of_le_of_lt j (Finset.card_lt_card u)

def test (all : List X) (edge : X → X → Bool) (x y : X) :=
  (visit all edge x all.length).contains y

theorem test_iff (cover : ∀ x, x ∈ all) (x y : X) :
    test all edge x y = true ↔ ReflTransGen (fun x z => edge x z = true) x y := by
  rw [test,List.contains_iff_mem]
  refine ⟨reachable cover,fun h => ?_⟩
  exact (progress cover h all.length).resolve_right
    (not_lt.mpr ((List.toFinset_card_le _).trans (bound cover _)))

end VertexDecision.Rim.Search
