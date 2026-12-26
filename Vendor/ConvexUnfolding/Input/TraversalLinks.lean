module

public import ConvexUnfolding.Input.TraversalCompleteness

/-!
# Actual BFS parent-link preservation

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
-/

@[expose] public section
namespace ConvexUnfolding.MaskAdapter

open MaskPermutation

/-- Every nonroot visit has a correctly labeled retained parent hinge. -/
def LinksValid (m : Mesh) (mask : List Bool) (r : List Visit) : Prop :=
  ∀i, 0<i → i<r.length → LinkMatches m mask r i

/-- Extending the queue cannot alter a valid existing parent link. -/
theorem linkMatches_append (m : Mesh) (mask : List Bool) (r tail : List Visit)
    (i : Nat) (hi : i<r.length) (h : LinkMatches m mask r i) :
    LinkMatches m mask (r++tail) i := by
  obtain ⟨hp,he,hb,hc⟩ := h
  have hpl : (visitAt r i).parent<r.length := by omega
  unfold LinkMatches
  rw [visitAt_append r tail i hi]
  dsimp only
  rw [visitAt_append r tail _ hpl]
  exact ⟨hp,he,hb,hc⟩

@[simp] theorem visitAt_append_one (r : List Visit) (v : Visit) :
    visitAt (r++[v]) r.length=v := by
  simp [visitAt,List.getD,List.getElem?_append]

/-- Appending one genuine derived hinge preserves all parent-link invariants. -/
theorem linksValid_append (m : Mesh) (mask : List Bool) (r : List Visit) (v : Visit)
    (hr : LinksValid m mask r) (hp : v.parent<r.length)
    (he : v.edge<m.edges.length) (hb : mask.getD v.edge false=true)
    (hc : Corresponds (edgeAt m v.edge) (visitAt r v.parent) v) :
    LinksValid m mask (r++[v]) := by
  intro i hip hi
  by_cases hil : i<r.length
  · exact linkMatches_append m mask r [v] i hil (hr i hip hil)
  · have hie : i=r.length := by simp only [List.length_append,List.length_singleton] at hi; omega
    subst i
    unfold LinkMatches
    rw [visitAt_append_one]
    dsimp only
    rw [visitAt_append r [v] _ hp]
    exact ⟨hp,he,hb,hc⟩

/-- The local inverse corner computation corresponds to the actual directed incidence. -/
theorem new_visit_corresponds (m : Mesh) (r : List Visit) (parent ei f : Nat)
    (pa pb ca cb : Fin 3) (he : EdgeValid m (edgeAt m ei))
    (hn : (if (edgeAt m ei).face0=(visitAt r parent).source then
        some ((edgeAt m ei).face1,(edgeAt m ei).left0,(edgeAt m ei).right0,
          (edgeAt m ei).left1,(edgeAt m ei).right1)
      else if (edgeAt m ei).face1=(visitAt r parent).source then
        some ((edgeAt m ei).face0,(edgeAt m ei).left1,(edgeAt m ei).right1,
          (edgeAt m ei).left0,(edgeAt m ei).right0)
      else none) = some (f,pa,pb,ca,cb)) :
    Corresponds (edgeAt m ei) (visitAt r parent)
      ⟨f,fromPair ca cb,parent,(visitAt r parent).order.inverse.index pa,
        (visitAt r parent).order.inverse.index pb,ei⟩ := by
  split at hn
  · rename_i hroot
    simp only [Option.some.injEq,Prod.mk.injEq] at hn
    rcases hn with ⟨rfl,rfl,rfl,rfl,rfl⟩
    refine Or.inl ⟨hroot,rfl,?_,?_,?_,?_⟩
    · exact inverse_index _ _
    · exact inverse_index _ _
    · exact fromPair_first _ _ he.2.2.2.2.1
    · exact fromPair_second _ _ he.2.2.2.2.1
  · split at hn
    · rename_i hroot
      simp only [Option.some.injEq,Prod.mk.injEq] at hn
      rcases hn with ⟨rfl,rfl,rfl,rfl,rfl⟩
      refine Or.inr ⟨hroot,rfl,?_,?_,?_,?_⟩
      · exact inverse_index _ _
      · exact inverse_index _ _
      · exact fromPair_first _ _ he.2.2.2.1
      · exact fromPair_second _ _ he.2.2.2.1
    · simp at hn

/-- A valid edge scan computes its new parent and corner fields correctly. -/
theorem scanEdge_links (m : Mesh) (mask : List Bool) (parent : Nat)
    (r : List Visit) (ei : Nat) (hr : LinksValid m mask r)
    (hp : parent<r.length) (hei : ei<m.edges.length)
    (he : EdgeValid m (edgeAt m ei)) :
    LinksValid m mask (scanEdge m mask parent r ei) := by
  unfold scanEdge
  split
  · exact hr
  · rename_i hkeep
    have hb : mask.getD ei false=true := by
      cases h : mask.getD ei false <;> simp_all
    dsimp only
    split
    · exact hr
    · rename_i f pa pb ca cb hnext
      split
      · exact hr
      · exact linksValid_append m mask r _ hr hp hei hb
          (new_visit_corresponds m r parent ei f pa pb ca cb he hnext)

/-- Folding all neighboring edge scans preserves every existing and new link. -/
theorem scanList_links (m : Mesh) (mask : List Bool) (parent : Nat)
    (es : List Nat) (r : List Visit) (hr : LinksValid m mask r)
    (hp : parent<r.length) (he : ∀e∈es, e<m.edges.length ∧ EdgeValid m (edgeAt m e)) :
    LinksValid m mask (es.foldl (fun s e => scanEdge m mask parent s e) r) := by
  induction es generalizing r with
  | nil => exact hr
  | cons e es ih =>
    have hee := he e (by simp)
    have hl := scanEdge_links m mask parent r e hr hp hee.1 hee.2
    obtain ⟨tail,ht⟩ := scanEdge_extends m mask parent r e
    have hp' : parent<(scanEdge m mask parent r e).length := by rw [ht,List.length_append]; omega
    exact ih _ hl hp' (fun e he' => he e (by simp [he']))

/-- Each processed parent preserves the invariant. -/
theorem scanParent_links (m : Mesh) (mask : List Bool) (parent : Nat)
    (r : List Visit) (hr : LinksValid m mask r)
    (he : ∀e, e<m.edges.length → EdgeValid m (edgeAt m e)) :
    LinksValid m mask (scanParent m mask parent r) := by
  unfold scanParent
  split
  · rename_i hp
    exact scanList_links m mask parent _ r hr hp
      (fun e he' => ⟨List.mem_range.mp he',he e (List.mem_range.mp he')⟩)
  · exact hr

/-- Parent links remain correct through every actual BFS step. -/
theorem bfsSteps_links (m : Mesh) (mask : List Bool) (fuel next : Nat)
    (r : List Visit) (hr : LinksValid m mask r)
    (he : ∀e, e<m.edges.length → EdgeValid m (edgeAt m e)) :
    LinksValid m mask (bfsSteps m mask fuel next r) := by
  induction fuel generalizing next r with
  | zero => exact hr
  | succ fuel ih => exact ih _ _ (scanParent_links m mask next r hr he)

/-- Every computed nonroot visit uses its actual retained labeled edge and corner map. -/
theorem traversal_links (m : Mesh) (mask : List Bool) (hm : MeshValid m) :
    LinksValid m mask (traversal m mask) := by
  rw [traversal_eq_bfsSteps m mask hm]
  apply bfsSteps_links m mask _ _ _ _ hm.2.2
  intro i hip hi
  simp only [List.length_singleton] at hi
  omega

/-- Source uniqueness and strict parents already prevent duplicate edge labels;
no coverage or full RouteValid assumption is used. -/
theorem links_edge_injective (m : Mesh) (mask : List Bool) (r : List Visit)
    (hn : (r.map Visit.source).Nodup) (hl : LinksValid m mask r)
    (i j : Nat) (hip : 0<i) (hjp : 0<j) (hi : i<r.length) (hj : j<r.length)
    (heq : (visitAt r i).edge=(visitAt r j).edge) : i=j := by
  obtain ⟨hpi,hei,hbi,hci⟩ := hl i hip hi
  obtain ⟨hpj,hej,hbj,hcj⟩ := hl j hjp hj
  rw [heq] at hci
  have hpiL : (visitAt r i).parent<r.length := by omega
  have hpjL : (visitAt r j).parent<r.length := by omega
  rcases hci with ⟨hia,hib,_⟩ | ⟨hia,hib,_⟩ <;>
    rcases hcj with ⟨hja,hjb,_⟩ | ⟨hja,hjb,_⟩
  · exact source_index_injective r hn i j hi hj (hib.symm.trans hjb)
  · have hij := source_index_injective r hn (visitAt r i).parent j hpiL hj (hia.symm.trans hjb)
    have hji := source_index_injective r hn (visitAt r j).parent i hpjL hi (hja.symm.trans hib)
    omega
  · have hij := source_index_injective r hn (visitAt r i).parent j hpiL hj (hia.symm.trans hjb)
    have hji := source_index_injective r hn (visitAt r j).parent i hpjL hi (hja.symm.trans hib)
    omega
  · exact source_index_injective r hn i j hi hj (hib.symm.trans hjb)

end ConvexUnfolding.MaskAdapter
