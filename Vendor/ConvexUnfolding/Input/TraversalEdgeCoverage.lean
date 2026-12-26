module

public import ConvexUnfolding.Input.TraversalLinks
public import ConvexUnfolding.Input.EdgeCardinality

/-!
# Every retained edge occurs in the computed connected tree route

Copyright (c) 2026 Robert D. Barish. Apache-2.0.
-/

@[expose] public section
namespace ConvexUnfolding.MaskAdapter

/-- Labels of the incoming edges of every nonroot visit. -/
def nonrootLabels (r : List Visit) : List Nat :=
  (List.range (r.length - 1)).map (fun j => (visitAt r (j+1)).edge)

theorem nonrootLabels_nodup (m : Mesh) (mask : List Bool) (r : List Visit)
    (hn : (r.map Visit.source).Nodup) (hl : LinksValid m mask r) :
    (nonrootLabels r).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  intro he
  have hi' : i < r.length - 1 := by simpa [nonrootLabels] using hi
  have hj' : j < r.length - 1 := by simpa [nonrootLabels] using hj
  have he' : (visitAt r (i+1)).edge = (visitAt r (j+1)).edge := by
    simpa [nonrootLabels] using he
  have heq := links_edge_injective m mask r hn hl (i+1) (j+1)
    (by omega) (by omega) (by omega) (by omega) he'
  omega

/-- Connectivity, the actual retained-edge count, and the computed BFS links
force every retained labeled edge to occur in exactly one nonroot position. -/
theorem traversal_edge_coverage (m : Mesh) (mask : List Bool)
    (hm : MeshValid m) (hc : MaskConnected m mask)
    (hlen : mask.length = m.edges.length)
    (hcount : mask.count true + 1 = m.faces.length) :
    ∀ e, e < m.edges.length → mask.getD e false = true →
      ∃ i, 0 < i ∧ i < (traversal m mask).length ∧
        (visitAt (traversal m mask) i).edge = e := by
  let r := traversal m mask
  have hrlen : r.length = m.faces.length := traversal_length_eq m mask hm hc
  have hn : (nonrootLabels r).Nodup :=
    nonrootLabels_nodup m mask r (traversal_sources_nodup m mask) (traversal_links m mask hm)
  have hsize : (nonrootLabels r).length = mask.count true := by
    simp only [nonrootLabels, List.length_map, List.length_range]
    omega
  have hlabels : ∀ e ∈ nonrootLabels r, e < mask.length ∧ mask.getD e false = true := by
    intro e he
    obtain ⟨j,hj,hje⟩ := List.mem_map.mp he
    have hj' : j < r.length - 1 := List.mem_range.mp hj
    have hlink := traversal_links m mask hm (j+1) (by omega)
      (by change j+1 < r.length; omega)
    rw [← hje]
    exact ⟨by rw [hlen]; exact hlink.2.1, hlink.2.2.1⟩
  intro e he hb
  have hmem := edge_labels_cover mask (nonrootLabels r) hn hsize hlabels e (by omega) hb
  obtain ⟨j,hj,hje⟩ := List.mem_map.mp hmem
  have hj' : j < r.length - 1 := List.mem_range.mp hj
  exact ⟨j+1, by omega, by change j+1 < r.length; omega, hje⟩

end ConvexUnfolding.MaskAdapter
