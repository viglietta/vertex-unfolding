module

public import ConvexUnfolding.Input.TraversalEdgeCoverage

/-!
# Complete deterministic traversal bridge for actual labeled tree masks

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
-/

@[expose] public section
namespace ConvexUnfolding.MaskAdapter

/-- All structural clauses other than edge coverage follow from the actual BFS
invariants and independent retained-graph connectivity. -/
theorem traversal_valid_of_coverage (m : Mesh) (mask : List Bool)
    (hm : MeshValid m) (hc : MaskConnected m mask)
    (hlen : mask.length=m.edges.length)
    (hcount : mask.count true+1=m.faces.length)
    (hcover : ∀e, e<m.edges.length → mask.getD e false=true →
      ∃i, 0<i ∧ i<(traversal m mask).length ∧
        (visitAt (traversal m mask) i).edge=e) :
    RouteValid m mask (traversal m mask) := by
  have hsize := traversal_length_eq m mask hm hc
  refine ⟨hlen,hsize,by rw [hsize]; exact hm.1,?_,?_,hcount,
    traversal_backward_inverse m mask hm,traversal_forward_inverse m mask hm hc,
    traversal_links m mask hm,hcover⟩
  · rw [traversal_root m mask hm]; rfl
  · rw [traversal_root m mask hm]; rfl

/-- Every connected retained graph with exactly F-1 selected labeled edges passes
all structural checks of the actual fixed-fuel BFS. No route witness is assumed. -/
theorem traversal_valid_of_connected (m : Mesh) (mask : List Bool)
    (hm : MeshValid m) (hlen : mask.length=m.edges.length)
    (hc : MaskConnected m mask) (hcount : mask.count true+1=m.faces.length) :
    RouteValid m mask (traversal m mask) :=
  traversal_valid_of_coverage m mask hm hc hlen hcount
    (traversal_edge_coverage m mask hm hc hlen hcount)

/-- Exact graph correctness of the executed traversal and all its structural checks. -/
theorem checkRoute_iff_connected (m : Mesh) (mask : List Bool) (hm : MeshValid m) :
    checkRoute m mask (traversal m mask)=true ↔
      mask.length=m.edges.length ∧ mask.count true+1=m.faces.length ∧ MaskConnected m mask := by
  rw [checkRoute_correct]
  constructor
  · intro hr
    exact ⟨hr.1,hr.2.2.2.2.2.1,route_connected m mask _ hr⟩
  · rintro ⟨hlen,hcount,hc⟩
    exact traversal_valid_of_connected m mask hm hlen hc hcount

open Lean.Grind Std TriangleSemantics
variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Complete original-label geometric correctness of the actual one-mask checker.
There is no computed-route validity premise on the right: graph connectivity
and the exact retained-edge count now imply all BFS, face and corner invariants. -/
theorem check_iff_connected_tree_geometric (m : Mesh) (mask : List Bool) :
    check m mask=true ↔
      MeshValid m ∧ mask.length=m.edges.length ∧
      mask.count true+1=m.faces.length ∧ MaskConnected m mask ∧ Geometric (K:=K) m mask := by
  rw [check_correct (K:=K)]
  constructor
  · rintro ⟨hm,hr,hg⟩
    exact ⟨hm,hr.1,hr.2.2.2.2.2.1,route_connected m mask _ hr,hg⟩
  · rintro ⟨hm,hlen,hcount,hc,hg⟩
    exact ⟨hm,traversal_valid_of_connected m mask hm hlen hc hcount,hg⟩

/-- On an input-valid incidence mesh, the checker is equivalent to independent
retained-graph connectivity, the tree edge count, and original-label geometry. -/
theorem check_on_valid_mesh (m : Mesh) (mask : List Bool) (hm : MeshValid m) :
    check m mask=true ↔
      mask.length=m.edges.length ∧ mask.count true+1=m.faces.length ∧
      MaskConnected m mask ∧ Geometric (K:=K) m mask := by
  rw [check_iff_connected_tree_geometric (K:=K)]
  exact ⟨fun h => h.2,fun h => ⟨hm,h⟩⟩

end ConvexUnfolding.MaskAdapter
