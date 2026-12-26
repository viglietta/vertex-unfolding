import VertexDecision.GridCost

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare
open scoped Classical

theorem blend_cost {a b : ℝ} (ne : a ≠ b) {S : Set ℝ} (fin : S.Finite) :
    ∃ p : Depth, SmallRat (S.ncard + 2) p.val ∧ blend a b p ∉ S := by
  let _ := fin.fintype
  let n := Fintype.card S + 1
  have q (i : Fin n) : SmallRat (S.ncard + 2) (testDepth i).val := by
    simpa [n,Set.fintypeCard_eq_ncard] using testDepth_cost i
  by_contra! e
  let f (i : Fin n) : S := ⟨blend a b (testDepth i),e _ (q i)⟩
  have inj : Function.Injective f := by
    intro i j h
    exact testDepth_injective (blend_inj ne (congrArg Subtype.val h))
  have no := Fintype.card_le_of_injective f inj
  simp [n] at no

theorem four_extra (S : Set ℝ) (a b c d : ℝ) :
    (insert a (insert b (insert c (insert d S)))).ncard + 2 ≤ S.ncard + 6 := by
  have u := Set.ncard_insert_le a (insert b (insert c (insert d S)))
  have v := Set.ncard_insert_le b (insert c (insert d S))
  have w := Set.ncard_insert_le c (insert d S)
  have z := Set.ncard_insert_le d S
  omega

theorem three_extra (S : Set ℝ) (a b c : ℝ) :
    (insert a (insert b (insert c S))).ncard + 2 ≤ S.ncard + 6 := by
  simpa using four_extra S a b c c

theorem two_extra (S : Set ℝ) (a b : ℝ) :
    (insert a (insert b S)).ncard + 2 ≤ S.ncard + 6 := by
  simpa using three_extra S a b b

theorem range_cost {I : Type} [Fintype I] (f : I → ℝ) :
    (Set.range f).ncard ≤ Fintype.card I := by
  rw [← Set.fintypeCard_eq_ncard]
  exact Fintype.card_range_le f

end VertexDecision.Cap.Patch
