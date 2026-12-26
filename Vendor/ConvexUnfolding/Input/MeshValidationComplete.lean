module

public import ConvexUnfolding.Input.HullIncidenceComplete

/-!
# Complete interpretation of actual hull-to-mesh validation

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
-/

@[expose] public section
namespace ConvexUnfolding.MeshValidationComplete

open Lean.Grind Std RationalArea SupportingFaces BinaryTarget
  HullVertices HullEdgeIncidence MeshHullGeometry HullIncidenceComplete
  SpatialDevelopmentCertificate ConnectedDevelopment

/-- The literal area annotations are positive and exactly satisfy their
rational spatial triangle area identities. This is independent of any mesh check. -/
def InputAreas (d : Data) : Prop :=
  ∀f, f∈d.faces → 0<f.area.value ∧
    AreaCertificate (spatialFace (points d) f).triangle f.area.value

theorem mapped_faceAt (d : Data) (es : List MaskAdapter.Edge) (i : Nat) (hi : i<d.faces.length) :
    MaskAdapter.faceAt ⟨d.faces.map (spatialFace (points d)),es⟩ i=
      spatialFace (points d) d.faces[i] := by
  unfold MaskAdapter.faceAt
  rw [←List.getElem_eq_getD (h:=by simpa using hi)]
  simp only [List.getElem_map]

theorem mapped_face_triangle (d : Data) (es : List MaskAdapter.Edge)
    (i : Nat) (hi : i<d.faces.length) :
    (MaskAdapter.faceAt ⟨d.faces.map (spatialFace (points d)),es⟩ i).triangle=
      labelTriangle (points d) ((faceLabels d).getD i ⟨0,0,0⟩) := by
  rw [mapped_faceAt d es i hi]
  unfold faceLabels
  rw [←List.getElem_eq_getD (h:=by simpa using hi),List.getElem_map]
  rfl

/-- Every edge generated from the actual accepted hull is valid in the literal
parsed spatial face array; no extra incidence or corner premise is needed. -/
theorem generated_mesh_valid (d : Data) (es : List MaskAdapter.Edge)
    (hscan : hullFacets (points d)=some (faceLabels d))
    (hmap : mapPartial (makeEdge (faceLabels d)) (edgeLabels (faceLabels d))=some es)
    (harea : InputAreas d) :
    MaskAdapter.MeshValid ⟨d.faces.map (spatialFace (points d)),es⟩ := by
  let m : MaskAdapter.Mesh := ⟨d.faces.map (spatialFace (points d)),es⟩
  have hlen := mapPartial_length _ _ _ hmap
  have hvlen := (hullFacets_input_checks (points d) (faceLabels d) hscan).1.1
  obtain ⟨f,hf,hfc⟩ := hullFacets_vertex_index_covered (points d) (faceLabels d) hscan 0 (by omega)
  obtain ⟨j,hj,hje⟩ := List.getElem_of_mem hf
  change MaskAdapter.MeshValid m
  refine ⟨?_,?_,?_⟩
  · have hj' : j<d.faces.length := by simpa [faceLabels] using hj
    simp only [m,List.length_map]
    omega
  · intro i hi
    have hi' : i<d.faces.length := by simpa [m] using hi
    have hh := harea d.faces[i] (List.getElem_mem hi')
    change 0<(MaskAdapter.faceAt ⟨d.faces.map (spatialFace (points d)),es⟩ i).area ∧ _
    rw [mapped_faceAt d es i hi']
    exact hh
  · intro i hi
    have hi' : i<es.length := hi
    have hie : i<(edgeLabels (faceLabels d)).length := by omega
    let e := (edgeLabels (faceLabels d)).getD i (0,0)
    let r := MaskAdapter.edgeAt m i
    have he : e∈edgeLabels (faceLabels d) := by
      dsimp [e]
      rw [←List.getElem_eq_getD (h:=hie)]
      exact List.getElem_mem hie
    have hmake : makeEdge (faceLabels d) e=some r :=
      mapPartial_index _ _ _ (0,0) MaskAdapter.defaultEdge hmap i hie
    obtain ⟨h0,h1,hinc,ha,hb,hc,hd⟩ := makeEdge_endpoint_geometry (points d) _ _ _ hmake
    have hdiff := makeEdge_distinct_faces _ _ _ hmake
    have hcorn := makeEdge_distinct_corners _ _ hscan _ he _ hmake
    have h0' : r.face0<d.faces.length := by simpa [faceLabels] using h0
    have h1' : r.face1<d.faces.length := by simpa [faceLabels] using h1
    change MaskAdapter.EdgeValid m r
    refine ⟨by simpa [m] using h0',by simpa [m] using h1',hdiff,hcorn.1,hcorn.2,?_,?_⟩
    · change spatialCorner (MaskAdapter.faceAt ⟨d.faces.map (spatialFace (points d)),es⟩ r.face0).triangle r.left0=
        spatialCorner (MaskAdapter.faceAt ⟨d.faces.map (spatialFace (points d)),es⟩ r.face1).triangle r.left1
      rw [mapped_face_triangle d es _ h0',mapped_face_triangle d es _ h1']
      exact ha.trans hc.symm
    · change spatialCorner (MaskAdapter.faceAt ⟨d.faces.map (spatialFace (points d)),es⟩ r.face0).triangle r.right0=
        spatialCorner (MaskAdapter.faceAt ⟨d.faces.map (spatialFace (points d)),es⟩ r.face1).triangle r.right1
      rw [mapped_face_triangle d es _ h0',mapped_face_triangle d es _ h1']
      exact hb.trans hd.symm

/-- The actual mesh conversion accepts every accepted literal hull with valid
area annotations. All edge construction and incidence checks are derived. -/
theorem meshFromData_exists_of_hull_and_areas (d : Data)
    (hscan : hullFacets (points d)=some (faceLabels d)) (harea : InputAreas d) :
    ∃m : MaskAdapter.Mesh, meshFromData d=some m := by
  obtain ⟨es,hmap⟩ := hull_edge_map_exists _ _ hscan
  let m : MaskAdapter.Mesh := ⟨d.faces.map (spatialFace (points d)),es⟩
  have hm : MaskAdapter.MeshValid m := generated_mesh_valid d es hscan hmap harea
  have hcheck : MaskAdapter.checkMesh m=true := (MaskAdapter.checkMesh_correct m).mpr hm
  have hs : checkAllSupports (points d) (faceLabels d)=true := hullFacets_all_supports _ _ hscan
  refine ⟨m,?_⟩
  simp [meshFromData,hscan,hs,hmap,hcheck,m]

/-- Conversely every accepted actual mesh proves all its literal area identities. -/
theorem meshFromData_inputAreas (d : Data) (m : MaskAdapter.Mesh)
    (h : meshFromData d=some m) : InputAreas d := by
  have hdec := meshFromData_decomposition d m h
  intro f hf
  obtain ⟨i,hi,hif⟩ := List.getElem_of_mem hf
  have hi' : i<m.faces.length := by rw [hdec.2.1,List.length_map]; exact hi
  have hh := hdec.2.2.2.2.1 i hi'
  have hface : MaskAdapter.faceAt m i=spatialFace (points d) f := by
    unfold MaskAdapter.faceAt
    rw [hdec.2.1,←List.getElem_eq_getD (h:=by simpa using hi),List.getElem_map,hif]
  rw [hface] at hh
  exact hh

/-- Exact acceptance equivalence for the whole actual hull-to-mesh adapter.
The only independent numerical conditions beyond the literal hull scan are the
specified positive exact area annotations. Two-facet incidence, all local corner
identifications, and mesh construction are theorems, not extra assumptions. -/
theorem meshFromData_nonempty_iff (d : Data) :
    (∃m : MaskAdapter.Mesh, meshFromData d=some m) ↔
    hullFacets (points d)=some (faceLabels d) ∧ InputAreas d := by
  constructor
  · rintro ⟨m,hm⟩
    exact ⟨(meshFromData_decomposition d m hm).1,meshFromData_inputAreas d m hm⟩
  · rintro ⟨hscan,harea⟩
    exact meshFromData_exists_of_hull_and_areas d hscan harea

end ConvexUnfolding.MeshValidationComplete
