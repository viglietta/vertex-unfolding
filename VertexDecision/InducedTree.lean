import VertexDecision.BasePins

noncomputable section
namespace VertexDecision.StrictTree
open Relation

theorem Tree.induced {U F : Type} [Fintype U] [Nonempty U] (T : Tree F) (e : U ↪ F)
    (path : ∀ x y : U, ReflTransGen (fun i j => T.adj (e i) (e j)) x y) :
    ∃ S : Tree U, ∀ i j, S.adj i j ↔ T.adj (e i) (e j) := by
  classical
  obtain ⟨r,_,low⟩ := Finset.exists_min_image Finset.univ (fun x => T.rank (e x))
    Finset.univ_nonempty
  let step := fun i j => e j ≠ T.root ∧ T.parent (e j) = e i
  have other (i j : U) (h : step i j) : j ≠ r := by
    rintro rfl
    have less := T.down (e j) h.1
    rw [h.2] at less
    exact (low i (Finset.mem_univ _)).not_gt less
  have reach (x : U) : ReflTransGen step r x := by
    induction path r x with
    | refl => exact .refl
    | @tail i j _ adj ih =>
      rcases adj with h|h
      · cases ih with
        | refl => exact (other j r h rfl).elim
        | @tail k _ s t =>
          have eq := e.injective (t.2.symm.trans h.2)
          exact eq ▸ s
      exact ih.tail h
  have pred (x : U) : ∃ i : U, x ≠ r → step i x := by
    cases reach x with
    | refl => exact ⟨r,fun h => (h rfl).elim⟩
    | @tail i _ _ h => exact ⟨i,fun _ => h⟩
  choose p hp using pred
  have down (i : U) (h : i ≠ r) : T.rank (e (p i)) < T.rank (e i) := by
    rw [← (hp i h).2]
    exact T.down _ (hp i h).1
  have edges (i j : U) : i ≠ r ∧ p i = j ↔ step j i := by
    constructor
    · rintro ⟨h,rfl⟩
      exact hp i h
    intro h
    have nr := other j i h
    exact ⟨nr,e.injective ((hp i nr).2.symm.trans h.2)⟩
  exact ⟨⟨r,p,fun i => T.rank (e i),down⟩,fun i j => or_congr (edges i j) (edges j i)⟩

end VertexDecision.StrictTree
