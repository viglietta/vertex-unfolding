import VertexDecision.DiskInstall

noncomputable section

namespace VertexDecision.DiskMap

theorem reserve_lt (k : Fin 3) (i j : Fin 8) :
    reserve k i < reserve k j ↔ i < j := by
  change (reserve k i).val < (reserve k j).val ↔ i.val < j.val
  unfold reserve
  split_ifs <;> simp

theorem reserve_consecutive (k : Fin 3) (i j : Fin 8) (n : i.val + 1 = j.val) :
    DiskSection.next (reserve k i) = reserve k j := by
  exact (by decide : ∀ k : Fin 3, ∀ i j : Fin 8, i.val + 1 = j.val →
    DiskSection.next (reserve k i) = reserve k j) k i j n

end VertexDecision.DiskMap

namespace VertexDecision.DiskSection.Seats
open Cap Cap.Links DiskMap
open scoped Classical

variable {D E : Type} {G : Links D E} (r : Seats G) (rank : End E → ℕ)

def Same (u v : End E) : Prop := G.port u = G.port v ∧ r.atRim u = r.atRim v

private theorem same_num {u v : End E} (same : r.Same u v) (eq : r.num u = r.num v) : u = v :=
  r.unique (Prod.ext same.1 (Prod.ext same.2 eq))

def key (u : End E) : ℕ := 8 * rank u + (r.num u).val

private theorem key_inj {u v : End E} (same : r.Same u v) (eq : r.key rank u = r.key rank v) :
    u = v := by
  apply r.same_num same
  unfold key at eq
  exact Fin.ext (by omega)

def trailing (u : End E) : Finset (Fin 8) :=
  Finset.univ.filter fun i => ∃ v, r.Same u v ∧ r.key rank u < r.key rank v ∧ r.num v = i

private theorem not_trailing (u : End E) : r.num u ∉ r.trailing rank u := by
  intro hit
  obtain ⟨_,v,same,lt,e⟩ := Finset.mem_filter.mp hit
  obtain rfl := r.same_num same e.symm
  exact (lt_irrefl _ lt)

private theorem bounded (u : End E) : (r.trailing rank u).card < 8 := by
  have ss : r.trailing rank u ⊂ Finset.univ :=
    ⟨Finset.subset_univ _,fun sub => r.not_trailing rank u (sub (Finset.mem_univ _))⟩
  simpa using Finset.card_lt_card ss

private theorem strict {u v : End E} (same : r.Same u v) (h : r.key rank u < r.key rank v) :
    (r.trailing rank v).card < (r.trailing rank u).card := by
  apply Finset.card_lt_card
  constructor
  · intro i e
    obtain ⟨_,z,s,lt,eq⟩ := Finset.mem_filter.mp e
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,⟨same.1.trans s.1,same.2.trans s.2⟩,
      h.trans lt,eq⟩
  · intro e
    exact r.not_trailing rank v (e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,same,h,rfl⟩))

def reversePlan : Seats G where
  atRim := r.atRim
  num u := ⟨(r.trailing rank u).card,r.bounded rank u⟩
  unique := by
    intro u v eq
    obtain ⟨p,e⟩ := Prod.mk.inj eq
    obtain ⟨q,e⟩ := Prod.mk.inj e
    have same : r.Same u v := ⟨p,q⟩
    rcases lt_trichotomy (r.key rank u) (r.key rank v) with a|a|a
    · exact ((r.strict rank same a).ne (congrArg Fin.val e.symm)).elim
    · exact r.key_inj rank same a
    exact ((r.strict rank ⟨p.symm,q.symm⟩ a).ne (congrArg Fin.val e)).elim

theorem reverse_num {u v : End E} (same : r.Same u v) (lt : rank u < rank v) :
    (r.reversePlan rank).num v < (r.reversePlan rank).num u :=
  r.strict rank same (by unfold key; omega)

theorem reverse_pick (b : Batch D) {u v : End E} (same : r.Same u v) (lt : rank u < rank v) :
    (r.reversePlan rank).pick b v < (r.reversePlan rank).pick b u := by
  have s : (r.reversePlan rank).atRim v = (r.reversePlan rank).atRim u := same.2.symm
  unfold pick
  rw [s,same.1,reserve_lt]
  exact r.reverse_num rank same lt

theorem reverse_point (rim : D → Fin 3 → Flare.V3) :
    (r.reversePlan rank).point rim = r.point rim := rfl

theorem reverse_supports {U : Type} (walls : Shell.Core U E → Flare.V3 → Prop)
    (rim : D → Fin 3 → Flare.V3) (s : E) (M : ℝ) :
    (r.reversePlan rank).supports walls rim s M ↔ r.supports walls rim s M := Iff.rfl

end VertexDecision.DiskSection.Seats
