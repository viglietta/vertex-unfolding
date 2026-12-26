import VertexDecision.SelectionTree

noncomputable section
namespace VertexDecision.StrictTree
open Flare ContactOptions Variants Relation Filter _root_.Topology
open scoped Classical

variable {F V : Type} {T : Tree F} {p : V → V3} {u : F → V → Prop}
    {z : F → V → V2} {v : F → V} {d : Frame F V} {flag : Bool} {S : Finset F}

def Tree.below (T : Tree F) (i x : F) :=
  ReflTransGen (fun a b => a ≠ T.root ∧ T.parent a = b) x i

theorem Tree.below_parent {i : F} (hi : i ≠ T.root) : ¬T.below i (T.parent i) := by
  intro bad
  have low (x y : F) (h : T.below y x) : T.rank y ≤ T.rank x := by
    induction h with
    | refl => exact le_rfl
    | @tail a b _ e ih =>
      rw [← e.2]
      exact (T.down _ e.1).le.trans ih
  exact (T.down _ hi).not_ge (low _ _ bad)

theorem Tree.below_iff {i x : F} (ne : x ≠ i) (nr : x ≠ T.root) :
    T.below i x ↔ T.below i (T.parent x) := by
  constructor
  · intro w
    rcases w.cases_head with h|⟨a,t,q⟩
    · exact (ne h).elim
    rw [t.2]
    exact q
  exact fun w => w.head ⟨nr,rfl⟩

structure Fit (p : V → V3) (u : F → V → Prop) (d : Frame F V) (flag : Bool)
    (T : Tree F) (v : F → V) (S : Finset F) (z : F → V → V2) : Prop where
  rigid : StrictTree.Metric p u z
  sign : flag = true → Up d z
  separate : ∀ i k, i ≠ k → Disjoint (interior (shape u z i)) (interior (shape u z k))
  gap : ∀ i k, i ≠ k → ¬T.adj i k → Disjoint (shape u z i) (shape u z k)
  meet : ∀ i, i ≠ T.root → Link u z i (T.parent i) (v i)
  opened : ∀ i ∈ S, i ≠ T.root →
    shape u z i ∩ shape u z (T.parent i) = {z i (v i)}

theorem Fit.full [Fintype F] (h : Fit p u d flag T v Finset.univ z) :
    Exact u z T := by
  intro i k ne
  refine ⟨?_,h.gap i k ne⟩
  rintro (⟨hi,rfl⟩|⟨hk,rfl⟩)
  · exact ⟨_,h.meet _ hi,h.opened _ (Finset.mem_univ _) hi⟩
  obtain ⟨a,b,c⟩ := h.meet _ hk
  refine ⟨_,⟨b,a,c.symm⟩,?_⟩
  rw [Set.inter_comm,← c]
  exact h.opened _ (Finset.mem_univ _) hk

theorem single_interior {A B : Set V2} {x : V2} (h : A ∩ B = {x}) :
    Disjoint (interior A) (interior B) := by
  have sub : interior A ∩ interior B ⊆ {x} := by
    rw [← h]
    exact Set.inter_subset_inter interior_subset interior_subset
  apply Set.disjoint_left.mpr
  intro y a b
  have eq : y = x := sub ⟨a,b⟩
  have op : IsOpen (interior A ∩ interior B) := isOpen_interior.inter isOpen_interior
  rw [Set.Subset.antisymm sub (Set.singleton_subset_iff.mpr
    (show x ∈ interior A ∩ interior B from eq ▸ (show y ∈ interior A ∩ interior B from ⟨a,b⟩)))] at op
  exact not_isOpen_singleton _ op

end VertexDecision.StrictTree
