import VertexDecision.RimCost
import Mathlib.Data.Fintype.Perm

namespace VertexDecision.SectorOrder

variable {X K : Type} [Fintype X] (key : X → K) (L R : X → ℕ)

open scoped Classical

theorem arrange :
    ∃ σ : Equiv.Perm X, (∀ i, key (σ i) = key i) ∧ ClearPairs key L (R ∘ σ) := by
  let n := 1 + ∑ i, R i + ∑ i, L i
  have large (i : X) : R i < n ∧ L i < n := by
    have a := Finset.single_le_sum (f:=R) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have b := Finset.single_le_sum (f:=L) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    unfold n
    omega
  let price (σ : Equiv.Perm X) (i : X) := charge n (L i) (R (σ i))
  let allowed := Finset.univ.filter (fun σ : Equiv.Perm X => ∀ i, key (σ i) = key i)
  have mem (σ : Equiv.Perm X) : σ ∈ allowed ↔ ∀ i, key (σ i) = key i := by simp [allowed]
  obtain ⟨σ,h,best⟩ := Finset.exists_min_image allowed (fun σ => ∑ i, price σ i)
    ⟨Equiv.refl X,(mem _).mpr (fun _ => rfl)⟩
  have good := (mem _).mp h
  refine ⟨σ,good,?_⟩
  intro i j eq a b c d ab bc cd p q
  have sep : i ≠ j := by
    intro z
    subst j
    rcases p with ⟨e,_⟩|⟨e,_⟩ <;> rcases q with ⟨f,_⟩|⟨f,_⟩ <;> omega
  have dn : d < n := by
    rcases q with ⟨_,u⟩|⟨u,_⟩
    · rw [← u]; exact (large (σ j)).1
    rw [← u]; exact (large j).2
  have cheap := crossed_cost ab bc cd dn p q
  let τ := (Equiv.swap i j).trans σ
  have ok : τ ∈ allowed := by
    apply (mem _).mpr
    intro k
    change key (σ (Equiv.swap i j k)) = _
    rw [good]
    by_cases e : k = i
    · rw [e,Equiv.swap_apply_left,eq]
    by_cases f : k = j
    · rw [f,Equiv.swap_apply_right,eq]
    rw [Equiv.swap_apply_of_ne_of_ne e f]
  have split (π : Equiv.Perm X) :
      (∑ k, price π k) = price π i + price π j +
        ∑ k ∈ (Finset.univ.erase i).erase j, price π k := by
    have e := Finset.add_sum_erase Finset.univ (price π) (Finset.mem_univ i)
    have f := Finset.add_sum_erase (Finset.univ.erase i) (price π)
      (Finset.mem_erase.mpr ⟨sep.symm,Finset.mem_univ j⟩)
    rw [← e,← f,add_assoc]
  have same : ∑ k ∈ (Finset.univ.erase i).erase j, price τ k =
      ∑ k ∈ (Finset.univ.erase i).erase j, price σ k := by
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨y,z⟩ := Finset.mem_erase.mp hk
    have x := (Finset.mem_erase.mp z).1
    simp only [price,τ,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne x y]
  have m := best τ ok
  rw [split,split τ,same] at m
  simp only [price,τ,Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right] at m
  exact cheap.not_ge (le_of_add_le_add_right m)

end VertexDecision.SectorOrder
