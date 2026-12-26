module

public import ConvexUnfolding.Input.TwoIncidentFacets

/-!
# Actual incidence scans and edge constructors succeed for accepted hulls

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
-/

@[expose] public section
namespace ConvexUnfolding.HullIncidenceComplete

open Lean.Grind Std RationalArea SupportingFaces FiniteHullGenerators
  RationalTriangleTransfer BinaryTarget ExtremeHull HullVertices HullDimension
  TriangleEdges ExposedSegments ExposedEdgeSoundness ExposedEdgeCompleteness
  HullEdgeIncidence MeshHullGeometry HullDimensionConverse EdgeNormalCone HullFacetUniqueness
  EdgeBoundaryPlanes TwoIncidentFacets

/-- The exact incidence filter has no duplicate face indices. -/
theorem incident_nodup (fs : List FacetLabel) (e : EdgeLabel) : (incident fs e).Nodup :=
  List.Pairwise.filter _ List.nodup_range

/-- The literal incidence list of each actual edge contains exactly two face
indices, proved from independent geometry and the actual hull scan. -/
theorem incident_length_two (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) (e : EdgeLabel) (he : e∈edgeLabels fs) :
    (incident fs e).length=2 := by
  have hedge := edgeLabels_exposedSegment (K:=Rat) vs fs hscan e he
  obtain ⟨fp,fm,hfp,hfm,hneq,hclass⟩ := exposedSegment_two_facets (K:=Rat) vs fs hscan
    (liftQ (pointAt vs e.1)) (liftQ (pointAt vs e.2)) hedge
  obtain ⟨ip,hip,hpe⟩ := List.getElem_of_mem hfp
  obtain ⟨im,him,hme⟩ := List.getElem_of_mem hfm
  have hpg : fs.getD ip ⟨0,0,0⟩=fp := by rw [←List.getElem_eq_getD (h:=hip)]; exact hpe
  have hmg : fs.getD im ⟨0,0,0⟩=fm := by rw [←List.getElem_eq_getD (h:=him)]; exact hme
  have hpn : ip≠im := by intro h; apply hneq; rw [←hpg,←hmg,h]
  have hfn := hullFacets_nodup vs fs hscan
  have hmem (i : Nat) : i∈incident fs e ↔ i=ip ∨ i=im := by
    constructor
    · intro hmi
      have hi := ((mem_incident_iff fs e i).mp hmi).1
      have hg : fs.getD i ⟨0,0,0⟩∈fs := by
        rw [←List.getElem_eq_getD (h:=hi)]
        exact List.getElem_mem hi
      have hgeo := (incident_iff_geometric (K:=Rat) vs fs hscan e he i hi).mp hmi
      rcases (hclass _ hg).mp hgeo with hf | hf
      · exact Or.inl ((List.Nodup.getD_inj hi hip hfn).mp (hf.trans hpg.symm))
      · exact Or.inr ((List.Nodup.getD_inj hi him hfn).mp (hf.trans hmg.symm))
    · intro hm
      rcases hm with hm | hm
      · subst i
        apply (incident_iff_geometric (K:=Rat) vs fs hscan e he ip hip).mpr
        rw [hpg]
        exact (hclass fp hfp).mpr (Or.inl rfl)
      · subst i
        apply (incident_iff_geometric (K:=Rat) vs fs hscan e he im him).mpr
        rw [hmg]
        exact (hclass fm hfm).mpr (Or.inr rfl)
  have hsubset : incident fs e⊆[ip,im] := by intro i hi; simpa using (hmem i).mp hi
  have hsubset' : [ip,im]⊆incident fs e := by intro i hi; apply (hmem i).mpr; simpa using hi
  have h1 := (incident_nodup fs e).length_le_of_subset hsubset
  have hnodup : [ip,im].Nodup := by simp [hpn]
  have h2 := hnodup.length_le_of_subset hsubset'
  simp only [List.length_cons,List.length_nil] at h1 h2
  omega

/-- In particular, the actual `makeEdge` match succeeds for every computed
edge label; two-incidence is a derived theorem rather than a promised field. -/
theorem makeEdge_exists (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) (e : EdgeLabel) (he : e∈edgeLabels fs) :
    ∃r : MaskAdapter.Edge, makeEdge fs e=some r := by
  have hlen := incident_length_two vs fs hscan e he
  have hp := List.eq_getElem_of_length_eq_two (incident fs e) hlen
  unfold makeEdge
  rw [hp]
  exact ⟨_,rfl⟩

/-- A partial map succeeds if each member's actual call succeeds. -/
theorem mapPartial_exists {α β : Type} (f : α → Option β) (xs : List α)
    (h : ∀x, x∈xs → ∃y, f x=some y) : ∃ys, mapPartial f xs=some ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨y,hy⟩ := h x (by simp)
    obtain ⟨ys,hys⟩ := ih (fun z hz => h z (by simp [hz]))
    exact ⟨y::ys,by simp [mapPartial,hy,hys]⟩

/-- The full actual edge extraction succeeds on every accepted hull. -/
theorem hull_edge_map_exists (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) :
    ∃es : List MaskAdapter.Edge, mapPartial (makeEdge fs) (edgeLabels fs)=some es :=
  mapPartial_exists _ _ (fun e he => makeEdge_exists vs fs hscan e he)

/-- Successful incidence construction always stores two different face indices. -/
theorem makeEdge_distinct_faces (fs : List FacetLabel) (e : EdgeLabel) (r : MaskAdapter.Edge)
    (h : makeEdge fs e=some r) : r.face0≠r.face1 := by
  have hh := incident_nodup fs e
  rw [(makeEdge_exact fs e r h).1] at hh
  simpa using hh

/-- On an accepted hull the two endpoint-local indices are different in each
incident face, as follows from the original distinct global vertex labels. -/
theorem makeEdge_distinct_corners (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) (e : EdgeLabel) (he : e∈edgeLabels fs)
    (r : MaskAdapter.Edge) (h : makeEdge fs e=some r) :
    r.left0≠r.right0 ∧ r.left1≠r.right1 := by
  have hbounds := edgeLabels_bounds vs fs hscan e he
  have hn := (hullFacets_input_checks vs fs hscan).1.2
  have hpoints : pointAt vs e.1≠pointAt vs e.2 := by
    intro hp
    have hi := pointAt_index_injective vs hn e.1 e.2 (by omega) hbounds.2 hp
    omega
  obtain ⟨h0,h1,hinc,ha,hb,hc,hd⟩ := makeEdge_endpoint_geometry vs fs e r h
  constructor
  · intro hh
    apply hpoints
    rw [←ha,←hb,hh]
  · intro hh
    apply hpoints
    rw [←hc,←hd,hh]

end ConvexUnfolding.HullIncidenceComplete
