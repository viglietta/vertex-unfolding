module

public import ConvexUnfolding.Polyhedron.Generator.HistoryAssociation

/-! Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
Generic exact indexed emission and backward coverage. The concrete reference
permutation supplies its checked index maps in the subsequent module. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.ReorderedEmission
open LiteralStellarBirth HistoryPlan CyclicHistory KeyedInterpreter DictionaryAlgebra LookupAssociation HistoryAssociation
open PairedHistory (Cell)

def cellAt {N : Nat} (cs : List Cell) (hlen : cs.length=N) (i : Fin N) : Cell :=
  cs[i.val]'(by rw [hlen]; exact i.isLt)

theorem cellAt_mem {N : Nat} (cs : List Cell) (hlen : cs.length=N) (i : Fin N) :
    cellAt cs hlen i∈cs :=
  List.mem_of_getElem? (List.getElem?_eq_getElem (by rw [hlen]; exact i.isLt))

theorem cellAt_covers {N : Nat} (cs : List Cell) (hlen : cs.length=N) (c : Cell) (hc : c∈cs) :
    ∃ i : Fin N, cellAt cs hlen i=c := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hc
  exact ⟨⟨i,by rw [hlen] at hi; exact hi⟩,he⟩

def reorderCell {N : Nat} (cs : List Cell) (hlen : cs.length=N)
    (forward : Fin N → Fin N) (turn : Fin N → Turn) (i : Fin N) : Cell :=
  let c := cellAt cs hlen (forward i)
  ⟨rotateLabels (turn i) c.labels,rotate (turn i) c.facet⟩

def reorder {N : Nat} (cs : List Cell) (hlen : cs.length=N)
    (forward : Fin N → Fin N) (turn : Fin N → Turn) : List Cell :=
  List.ofFn (reorderCell cs hlen forward turn)

@[simp] theorem reorder_length {N : Nat} (cs : List Cell) (hlen : cs.length=N)
    (forward : Fin N → Fin N) (turn : Fin N → Turn) :
    (reorder cs hlen forward turn).length=N := List.length_ofFn

theorem reorder_forward {N : Nat} (cs : List Cell) (hlen : cs.length=N)
    (forward : Fin N → Fin N) (turn : Fin N → Turn) (P : EFacet → Prop)
    (hr : ∀ r f, P f → P (rotate r f)) (hs : ∀ c, c∈cs → P c.facet) :
    ∀ c, c∈reorder cs hlen forward turn → P c.facet := by
  intro c hc
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
  exact hr (turn i) _ (hs _ (cellAt_mem cs hlen (forward i)))

theorem reorder_backward {N : Nat} (cs : List Cell) (hlen : cs.length=N)
    (forward backward : Fin N → Fin N) (turn : Fin N → Turn)
    (hinverse : ∀ i, forward (backward i)=i) (P : EFacet → Prop)
    (hr : ∀ r f, P (rotate r f) → P f)
    (hout : ∀ c, c∈reorder cs hlen forward turn → P c.facet) :
    ∀ c, c∈cs → P c.facet := by
  intro c hc
  obtain ⟨i,he⟩ := cellAt_covers cs hlen c hc
  have hm : reorderCell cs hlen forward turn (backward i)∈reorder cs hlen forward turn :=
    List.mem_ofFn.mpr ⟨backward i,rfl⟩
  have hh := hout _ hm
  change P (rotate (turn (backward i)) (cellAt cs hlen (forward (backward i))).facet) at hh
  rw [hinverse i,he] at hh
  exact hr (turn (backward i)) c.facet hh

theorem reorder_frame {N : Nat} (state : State) (cs : List Cell) (hlen : cs.length=N)
    (forward : Fin N → Fin N) (turn : Fin N → Turn) (hf : Frame state cs) :
    Frame state (reorder cs hlen forward turn) := by
  refine ⟨hf.1,?_⟩
  intro c hc
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
  exact readFacet_rotates state _ _ (turn i) hf.1 (hf.2 _ (cellAt_mem cs hlen (forward i)))

theorem reorder_readFaces {N : Nat} (state : State) (cs : List Cell) (hlen : cs.length=N)
    (forward : Fin N → Fin N) (turn : Fin N → Turn) (hf : Frame state cs) :
    readFaces state ((reorder cs hlen forward turn).map Cell.labels)=
      some ((reorder cs hlen forward turn).map Cell.facet) :=
  readFaces_of_frame state _ (reorder_frame state cs hlen forward turn hf)

end ConvexUnfolding.SectionC.ReorderedEmission
