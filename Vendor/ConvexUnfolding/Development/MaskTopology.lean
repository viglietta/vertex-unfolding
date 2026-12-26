module

public import ConvexUnfolding.Development.MaskAdapterCorrectness

/-!
# Actual retained-edge reachability recovered from checked traversal data

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
-/

@[expose] public section
namespace ConvexUnfolding.MaskAdapter

open ConnectedDevelopment

/-- Adjacency uses a retained labeled edge of the actual incidence list. -/
def Adjacent (m : Mesh) (mask : List Bool) (f g : Nat) : Prop :=
  ∃ei, ei<m.edges.length ∧ mask.getD ei false=true ∧
    (((edgeAt m ei).face0=f ∧ (edgeAt m ei).face1=g) ∨
     ((edgeAt m ei).face1=f ∧ (edgeAt m ei).face0=g))

/-- Graph connectivity via finite edge paths, independently of the BFS algorithm. -/
def MaskConnected (m : Mesh) (mask : List Bool) : Prop :=
  ∀f, f<m.faces.length → Reach (Adjacent m mask) 0 f

/-- Every generated-order parent is a real retained dual-graph neighbor. -/
theorem link_adjacent (m : Mesh) (mask : List Bool) (r : List Visit) (i : Nat)
    (h : LinkMatches m mask r i) :
    Adjacent m mask (visitAt r (visitAt r i).parent).source (visitAt r i).source := by
  obtain ⟨hp,he,hb,hc⟩ := h
  refine ⟨(visitAt r i).edge,he,hb,?_⟩
  rcases hc with ⟨h0,h1,_⟩ | ⟨h0,h1,_⟩
  · exact Or.inl ⟨h0,h1⟩
  · exact Or.inr ⟨h0,h1⟩

/-- The checked permutation and strict parent order imply actual graph connectivity. -/
theorem route_connected (m : Mesh) (mask : List Bool) (r : List Visit)
    (hr : RouteValid m mask r) : MaskConnected m mask := by
  obtain ⟨hlen,hsize,hpos,hroot,horder,hcount,hinv,hfor,hlink,hcover⟩ := hr
  have hreach : ∀i, i<r.length → Reach (Adjacent m mask) 0 (visitAt r i).source := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      by_cases hz : i=0
      · subst i
        rw [hroot]
        exact .refl
      · have hip : 0<i := by omega
        have hl := hlink i hip hi
        have hp := hl.1
        have hpl : (visitAt r i).parent<r.length := by omega
        exact Reach.step (ih _ hp hpl) (link_adjacent m mask r i hl)
  intro f hf
  obtain ⟨hi,hs⟩ := hfor f hf
  rw [←hs]
  exact hreach _ hi

/-- Distinct nonroot visits cannot claim the same retained edge label. -/
theorem route_edge_injective (m : Mesh) (mask : List Bool) (r : List Visit)
    (hr : RouteValid m mask r) (i j : Nat) (hip : 0<i) (hjp : 0<j)
    (hi : i<r.length) (hj : j<r.length)
    (heq : (visitAt r i).edge=(visitAt r j).edge) : i=j := by
  have hlinks := hr.2.2.2.2.2.2.2.2.1
  obtain ⟨hpi,hei,hbi,hci⟩ := hlinks i hip hi
  obtain ⟨hpj,hej,hbj,hcj⟩ := hlinks j hjp hj
  rw [heq] at hci
  have hpiL : (visitAt r i).parent<r.length := by omega
  have hpjL : (visitAt r j).parent<r.length := by omega
  rcases hci with ⟨hia,hib,_⟩ | ⟨hia,hib,_⟩ <;>
    rcases hcj with ⟨hja,hjb,_⟩ | ⟨hja,hjb,_⟩
  · exact route_source_injective m mask r hr i j hi hj (hib.symm.trans hjb)
  · have hij := route_source_injective m mask r hr (visitAt r i).parent j hpiL hj
        (hia.symm.trans hjb)
    have hji := route_source_injective m mask r hr (visitAt r j).parent i hpjL hi
        (hja.symm.trans hib)
    omega
  · have hij := route_source_injective m mask r hr (visitAt r i).parent j hpiL hj
        (hia.symm.trans hjb)
    have hji := route_source_injective m mask r hr (visitAt r j).parent i hpjL hi
        (hja.symm.trans hib)
    omega
  · exact route_source_injective m mask r hr i j hi hj (hib.symm.trans hjb)

/-- Edge coverage is a bijection with nonroot visits, not a many-to-one certificate. -/
theorem route_edge_unique (m : Mesh) (mask : List Bool) (r : List Visit)
    (hr : RouteValid m mask r) (e : Nat) (he : e<m.edges.length)
    (hb : mask.getD e false=true) :
    ∃i, 0<i ∧ i<r.length ∧ (visitAt r i).edge=e ∧
      ∀j, 0<j → j<r.length → (visitAt r j).edge=e → j=i := by
  obtain ⟨i,hip,hi,hie⟩ := hr.2.2.2.2.2.2.2.2.2 e he hb
  refine ⟨i,hip,hi,hie,?_⟩
  intro j hjp hj hje
  exact route_edge_injective m mask r hr j i hjp hip hj hi (hje.trans hie.symm)

/-- Acceptance cannot hide a disconnected selected graph or an incorrect edge count. -/
theorem accepted_connected_and_edge_count (m : Mesh) (mask : List Bool)
    (h : check m mask=true) :
    MaskConnected m mask ∧ mask.count true+1=m.faces.length ∧ mask.length=m.edges.length := by
  have hr := ((check_correct (K:=Rat) m mask).mp h).2.1
  exact ⟨route_connected m mask _ hr,hr.2.2.2.2.2.1,hr.1⟩

end ConvexUnfolding.MaskAdapter
