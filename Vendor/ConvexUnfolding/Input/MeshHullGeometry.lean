module

public import ConvexUnfolding.Input.HullEdgeIncidence

/-!
# Actual parsed mesh records denote the complete independent hull geometry

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
-/

@[expose] public section
namespace ConvexUnfolding.MeshHullGeometry

open Lean.Grind Std RationalArea SupportingFaces FiniteHullGenerators
  RationalTriangleTransfer BinaryTarget ExtremeHull HullVertices HullDimension
  TriangleEdges ExposedSegments ExposedEdgeSoundness ExposedEdgeCompleteness
  HullEdgeIncidence SpatialDevelopmentCertificate ConnectedDevelopment
attribute [local instance] Semiring.natCast Ring.intCast

/-- Every accepted spatial face record is exactly the triangle of the same
position in the actual hull-label list. -/
theorem mesh_face_triangle (d : Data) (m : MaskAdapter.Mesh)
    (h : meshFromData d=some m) (i : Nat) (hi : i<m.faces.length) :
    (MaskAdapter.faceAt m i).triangle=
      labelTriangle (points d) ((faceLabels d).getD i ⟨0,0,0⟩) := by
  have hf := (meshFromData_decomposition d m h).2.1
  have hi' : i<d.faces.length := by rw [hf,List.length_map] at hi; exact hi
  unfold MaskAdapter.faceAt
  rw [hf,←List.getElem_eq_getD (h:=by simpa using hi')]
  simp only [List.getElem_map]
  unfold faceLabels
  rw [←List.getElem_eq_getD (h:=by simpa using hi'),List.getElem_map]
  rfl

/-- The accepted edge array has exactly one position for each computed sorted
label, in that original order. -/
theorem mesh_edge_index (d : Data) (m : MaskAdapter.Mesh)
    (h : meshFromData d=some m) :
    m.edges.length=(edgeLabels (faceLabels d)).length ∧
    ∀i, i<m.edges.length →
      makeEdge (faceLabels d) ((edgeLabels (faceLabels d)).getD i (0,0))=
        some (MaskAdapter.edgeAt m i) := by
  have hmap := (meshFromData_decomposition d m h).2.2.1
  have hlen := mapPartial_length _ _ _ hmap
  refine ⟨hlen,?_⟩
  intro i hi
  exact mapPartial_index _ _ _ (0,0) MaskAdapter.defaultEdge hmap i (by omega)

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Different computed edge labels cannot describe the same unordered pair
of ambient points. The original vertex list is injective and indices increase. -/
theorem edgeLabel_points_injective (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) (e f : EdgeLabel)
    (he : e∈edgeLabels fs) (hf : f∈edgeLabels fs)
    (hpoints :
      (liftQ (K:=K) (pointAt vs e.1)=liftQ (pointAt vs f.1) ∧
       liftQ (K:=K) (pointAt vs e.2)=liftQ (pointAt vs f.2)) ∨
      (liftQ (K:=K) (pointAt vs e.1)=liftQ (pointAt vs f.2) ∧
       liftQ (K:=K) (pointAt vs e.2)=liftQ (pointAt vs f.1))) : e=f := by
  have hb := edgeLabels_bounds vs fs hscan e he
  have hb' := edgeLabels_bounds vs fs hscan f hf
  have hn := (hullFacets_input_checks vs fs hscan).1.2
  rcases hpoints with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · have h0' := pointAt_index_injective vs hn e.1 f.1 (by omega) (by omega)
      (liftQ_injective _ _ h0)
    have h1' := pointAt_index_injective vs hn e.2 f.2 hb.2 hb'.2
      (liftQ_injective _ _ h1)
    exact Prod.ext h0' h1'
  · have h0' := pointAt_index_injective vs hn e.1 f.2 (by omega) hb'.2
      (liftQ_injective _ _ h0)
    have h1' := pointAt_index_injective vs hn e.2 f.1 hb.2 (by omega)
      (liftQ_injective _ _ h1)
    have hfalse : False := by omega
    exact hfalse.elim

/-- Every independent exposed segment corresponds to exactly one actual
sorted global edge label, without counting endpoint order as a choice. -/
theorem exposedSegment_unique_edgeLabel (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) (a b : Point3 K)
    (h : ExposedSegment (VertexSet vs) a b) :
    ∃e : EdgeLabel, e∈edgeLabels fs ∧
      ((a=liftQ (pointAt vs e.1) ∧ b=liftQ (pointAt vs e.2)) ∨
       (a=liftQ (pointAt vs e.2) ∧ b=liftQ (pointAt vs e.1))) ∧
      ∀f : EdgeLabel, f∈edgeLabels fs →
      ((a=liftQ (pointAt vs f.1) ∧ b=liftQ (pointAt vs f.2)) ∨
       (a=liftQ (pointAt vs f.2) ∧ b=liftQ (pointAt vs f.1))) → f=e := by
  obtain ⟨e,he,hend⟩ := exposedSegment_has_edgeLabel vs fs hscan a b h
  refine ⟨e,he,hend,?_⟩
  intro f hf hend'
  apply edgeLabel_points_injective (K:=K) vs fs hscan f e hf he
  rcases hend with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rcases hend' with ⟨ha',hb'⟩ | ⟨ha',hb'⟩
  · exact Or.inl ⟨ha'.symm.trans ha,hb'.symm.trans hb⟩
  · exact Or.inr ⟨hb'.symm.trans hb,ha'.symm.trans ha⟩
  · exact Or.inr ⟨ha'.symm.trans ha,hb'.symm.trans hb⟩
  · exact Or.inl ⟨hb'.symm.trans hb,ha'.symm.trans ha⟩

/-- Every actual mesh-edge position denotes the same unique genuine edge as
its sorted global label, and its stored face/corner data locate precisely that
edge in both spatial triangles. -/
theorem mesh_edge_geometry (d : Data) (m : MaskAdapter.Mesh)
    (h : meshFromData d=some m) (i : Nat) (hi : i<m.edges.length) :
    let vs := points d
    let fs := faceLabels d
    let e := (edgeLabels fs).getD i (0,0)
    let r := MaskAdapter.edgeAt m i
    e∈edgeLabels fs ∧
    ExposedSegment (VertexSet (K:=K) vs) (liftQ (pointAt vs e.1)) (liftQ (pointAt vs e.2)) ∧
    incident fs e=[r.face0,r.face1] ∧
    spatialCorner (MaskAdapter.faceAt m r.face0).triangle r.left0=pointAt vs e.1 ∧
    spatialCorner (MaskAdapter.faceAt m r.face0).triangle r.right0=pointAt vs e.2 ∧
    spatialCorner (MaskAdapter.faceAt m r.face1).triangle r.left1=pointAt vs e.1 ∧
    spatialCorner (MaskAdapter.faceAt m r.face1).triangle r.right1=pointAt vs e.2 := by
  dsimp only
  have hdec := meshFromData_decomposition d m h
  have hind := mesh_edge_index d m h
  have hmake := hind.2 i hi
  have hlabel : (edgeLabels (faceLabels d)).getD i (0,0)∈edgeLabels (faceLabels d) := by
    rw [←List.getElem_eq_getD (h:=by omega)]
    exact List.getElem_mem (by omega)
  have hedge := edgeLabels_exposedSegment (K:=K) _ _ hdec.1 _ hlabel
  obtain ⟨h0,h1,hinc,ha,hb,hc,hd⟩ := makeEdge_endpoint_geometry (points d) _ _ _ hmake
  have hlength : (faceLabels d).length=m.faces.length := by
    rw [hdec.2.1]
    simp [faceLabels]
  have h0' : (MaskAdapter.edgeAt m i).face0<m.faces.length := by omega
  have h1' : (MaskAdapter.edgeAt m i).face1<m.faces.length := by omega
  refine ⟨hlabel,hedge,hinc,?_,?_,?_,?_⟩
  · rw [mesh_face_triangle d m h _ h0']
    exact ha
  · rw [mesh_face_triangle d m h _ h0']
    exact hb
  · rw [mesh_face_triangle d m h _ h1']
    exact hc
  · rw [mesh_face_triangle d m h _ h1']
    exact hd

end ConvexUnfolding.MeshHullGeometry
