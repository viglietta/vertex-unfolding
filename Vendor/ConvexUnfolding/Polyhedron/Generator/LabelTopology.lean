module

public import ConvexUnfolding.Polyhedron.Generator.DictionaryAlgebra

/-! Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
Fresh stellar vertex labels preserve distinct unordered face keys. This is the
combinatorial fact needed for exact dictionary deletion and insertion. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.LabelTopology
open LiteralStellarBirth HistoryPlan CyclicHistory KeyedInterpreter DictionaryAlgebra
open PairedHistory (Cell)
open StellarHistoryJet (Birth)

def Simple (cs : List Cell) : Prop := ∀ c, c∈cs → (corners c.labels).Nodup
def Distinct (cs : List Cell) : Prop := cs.Pairwise (fun c d => ¬SameFace c.labels d.labels)
def Fresh (v : Nat) (cs : List Cell) : Prop := ∀ c, c∈cs → v∉corners c.labels

theorem children_simple (t : Labels) (v : Nat) (f : EFacet) (b : Birth)
    (ht : (corners t).Nodup) (hv : v∉corners t) : Simple (PairedHistory.children t v f b) := by
  have hd : (t.1≠t.2.1 ∧ t.1≠t.2.2) ∧ t.2.1≠t.2.2 := by simpa [corners] using ht
  have hn : v≠t.1 ∧ v≠t.2.1 ∧ v≠t.2.2 := by simpa [corners] using hv
  intro c hc
  simp only [PairedHistory.children,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl <;> simp only [corners,List.nodup_cons,List.mem_cons,
    List.not_mem_nil,not_false_eq_true,and_true,List.nodup_nil] <;> grind only

theorem children_distinct (t : Labels) (v : Nat) (f : EFacet) (b : Birth)
    (ht : (corners t).Nodup) (hv : v∉corners t) : Distinct (PairedHistory.children t v f b) := by
  obtain ⟨h01,h02,h12⟩ := child_keys_separate t v ht hv
  simp only [Distinct,PairedHistory.children,List.pairwise_cons,List.mem_cons,
    List.not_mem_nil,or_false]
  refine ⟨?_,?_,?_⟩
  · intro c hc
    rcases hc with rfl | rfl
    · exact h01
    · exact h02
  · intro c hc
    cases hc
    exact h12
  · simp

theorem new_not_old (t : Labels) (v : Nat) (f : EFacet) (b : Birth)
    (old child : Cell) (hv : v∉corners old.labels)
    (hc : child∈PairedHistory.children t v f b) : ¬SameFace old.labels child.labels := by
  have hlabel : child.labels∈HistoryPlan.children t v := by
    rw [←PairedHistory.children_labels t v f b]
    exact List.mem_map.mpr ⟨child,hc,rfl⟩
  exact fresh_not_child t old.labels v hv child.labels hlabel

theorem parent_simple (cs : List Cell) (o : Operation) (c : Cell)
    (hc : cs[o.address.facetIndex]?=some c)
    (he : rotateLabels o.address.turn c.labels=o.address.parent)
    (hs : Simple cs) : (corners o.address.parent).Nodup := by
  rw [←he]
  exact (rotate_same o.address.turn c.labels).nodup_iff.mpr (hs c (List.mem_of_getElem? hc))

theorem retained_not_parent (cs : List Cell) (o : Operation) (c : Cell)
    (hc : cs[o.address.facetIndex]?=some c)
    (he : rotateLabels o.address.turn c.labels=o.address.parent)
    (hu : Distinct cs) (d : Cell)
    (hd : d∈cs.take o.address.facetIndex ∨ d∈cs.drop (o.address.facetIndex+1)) :
    ¬SameFace d.labels o.address.parent := by
  obtain ⟨hi,hic⟩ := List.getElem?_eq_some_iff.mp hc
  have hdecomp : cs.take o.address.facetIndex ++ c::cs.drop (o.address.facetIndex+1)=cs := by
    rw [←hic,List.getElem_cons_drop hi,List.take_append_drop]
  have hh : Distinct (cs.take o.address.facetIndex ++ c::cs.drop (o.address.facetIndex+1)) := by
    rw [hdecomp]
    exact hu
  obtain ⟨_,ht,hcross⟩ := List.pairwise_append.mp hh
  obtain ⟨hct,_⟩ := List.pairwise_cons.mp ht
  have hpc : SameFace o.address.parent c.labels := by rw [←he]; exact rotate_same _ _
  intro h
  have hdc := same_trans h hpc
  rcases hd with hp | hs
  · exact hcross d hp c (by simp) hdc
  · exact hct d hs (same_symm hdc)

theorem replacement_properties (cs : List Cell) (o : Operation) (c : Cell)
    (hc : cs[o.address.facetIndex]?=some c)
    (he : rotateLabels o.address.turn c.labels=o.address.parent)
    (hs : Simple cs) (hu : Distinct cs) (hv : Fresh o.address.vertex cs) :
    let out := cs.take o.address.facetIndex ++
      PairedHistory.children o.address.parent o.address.vertex (rotate o.address.turn c.facet) o.birth ++
      cs.drop (o.address.facetIndex+1)
    Simple out ∧ Distinct out := by
  have hparent := parent_simple cs o c hc he hs
  have hnew : o.address.vertex∉corners o.address.parent := by
    rw [←he]
    intro hm
    exact hv c (List.mem_of_getElem? hc) ((same_mem (rotate_same o.address.turn c.labels) _).mp hm)
  have hcs := children_simple o.address.parent o.address.vertex (rotate o.address.turn c.facet) o.birth hparent hnew
  have hcu := children_distinct o.address.parent o.address.vertex (rotate o.address.turn c.facet) o.birth hparent hnew
  obtain ⟨hi,hic⟩ := List.getElem?_eq_some_iff.mp hc
  have hdecomp : cs.take o.address.facetIndex ++ c::cs.drop (o.address.facetIndex+1)=cs := by
    rw [←hic,List.getElem_cons_drop hi,List.take_append_drop]
  have hh : Distinct (cs.take o.address.facetIndex ++ c::cs.drop (o.address.facetIndex+1)) := by
    rw [hdecomp]
    exact hu
  obtain ⟨hp,ht,hcross⟩ := List.pairwise_append.mp hh
  have hr := (List.pairwise_cons.mp ht).2
  constructor
  · intro d hd
    simp only [List.mem_append] at hd
    rcases hd with (hl | hm) | hr
    · exact hs d (List.mem_of_mem_take hl)
    · exact hcs d hm
    · exact hs d (List.mem_of_mem_drop hr)
  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_append.mpr ⟨hp,hcu,?_⟩,hr,?_⟩
    · intro old hold child hchild
      exact new_not_old _ _ _ _ old child (hv old (List.mem_of_mem_take hold)) hchild
    · intro left hleft right hright
      rcases List.mem_append.mp hleft with hold | hchild
      · exact hcross left hold right (by simp [hright])
      · intro h
        exact new_not_old _ _ _ _ right left (hv right (List.mem_of_mem_drop hright)) hchild (same_symm h)

end ConvexUnfolding.SectionC.LabelTopology
