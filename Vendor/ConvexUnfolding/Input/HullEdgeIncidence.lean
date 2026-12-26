module

public import ConvexUnfolding.Input.ExposedEdgeCompleteness

/-!
# Exact sorted labels, local corners, and generated edge incidence

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
-/

@[expose] public section
namespace ConvexUnfolding.HullEdgeIncidence

open Lean.Grind Std RationalArea SupportingFaces FiniteHullGenerators
  RationalTriangleTransfer BinaryTarget ExtremeHull HullVertices HullDimension
  TriangleEdges FinitePlanePerturb ExposedSegments ExposedEdgeSoundness
  ExposedEdgeCompleteness SpatialDevelopmentCertificate ConnectedDevelopment
attribute [local instance] Semiring.natCast Ring.intCast

/-- The actual spatial triangle denoted by a sorted facet triple. -/
def labelTriangle (vs : List Q3) (f : FacetLabel) : SpatialTriangle :=
  ⟨pointAt vs f.a,pointAt vs f.b,pointAt vs f.c⟩

/-- The literal local-corner selection recovers the supplied global index. -/
theorem localCorner_correct (vs : List Q3) (f : FacetLabel) (v : Nat)
    (hv : containsVertex f v=true) :
    spatialCorner (labelTriangle vs f) (localCorner f v)=pointAt vs v := by
  have hc : v=f.a ∨ v=f.b ∨ v=f.c := by simpa only [containsVertex,decide_eq_true_eq] using hv
  unfold localCorner
  split
  next ha => simp [ha,labelTriangle,spatialCorner]
  next ha =>
    split
    next hb => simp [hb,labelTriangle,spatialCorner]
    next hb =>
      have he : v=f.c := by grind
      simp [he,labelTriangle,spatialCorner]

/-- Membership in the actual incidence filter is precisely shared global labels. -/
theorem mem_incident_iff (fs : List FacetLabel) (e : EdgeLabel) (i : Nat) :
    i∈incident fs e ↔ i<fs.length ∧
      containsVertex (fs.getD i ⟨0,0,0⟩) e.1=true ∧
      containsVertex (fs.getD i ⟨0,0,0⟩) e.2=true := by
  simp [incident]

/-- Every computed edge uses two increasing, in-range original vertex indices. -/
theorem edgeLabels_bounds (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) (e : EdgeLabel) (he : e∈edgeLabels fs) :
    e.1<e.2 ∧ e.2<vs.length := by
  obtain ⟨f,hf,h⟩ := (mem_edgeLabels_iff fs e).mp he
  have hc := (mem_candidates _ f).mp ((hullFacets_membership vs fs hscan f).mp hf).1
  rcases h with rfl | rfl | rfl <;> dsimp <;> omega

/-- Deduplication really produces a duplicate-free list. -/
theorem unique_nodup {α : Type} [DecidableEq α] (xs : List α) : (unique xs).Nodup := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih =>
    by_cases hx : x∈xs
    · simp [unique,hx,ih]
    · simp [unique,hx,List.nodup_cons,mem_unique,ih]

theorem edgeLabels_nodup (fs : List FacetLabel) : (edgeLabels fs).Nodup := by
  exact (List.Perm.nodup_iff (List.mergeSort_perm _ _)).mpr (unique_nodup _)

/-- Actual edge labels are sorted lexicographically by their original indices. -/
theorem edgeLabels_sorted (fs : List FacetLabel) :
    (edgeLabels fs).Pairwise (fun e f => e.1<f.1 ∨ (e.1=f.1 ∧ e.2≤f.2)) := by
  have ht : ∀a b c : EdgeLabel, edgeLE a b=true → edgeLE b c=true → edgeLE a c=true := by
    intro a b c hab hbc
    simp only [edgeLE,decide_eq_true_eq] at *
    omega
  have htotal : ∀a b : EdgeLabel, (edgeLE a b || edgeLE b a)=true := by
    intro a b
    simp only [edgeLE,Bool.or_eq_true,decide_eq_true_eq]
    omega
  simpa [edgeLabels,edgeLE] using List.pairwise_mergeSort ht htotal (unique (edgeOccurrences fs))

/-- Successful literal edge construction records exactly its two incident
face indices and the deterministic four local endpoint indices. -/
theorem makeEdge_exact (fs : List FacetLabel) (e : EdgeLabel) (r : MaskAdapter.Edge)
    (h : makeEdge fs e=some r) :
    incident fs e=[r.face0,r.face1] ∧
    r.left0=localCorner (fs.getD r.face0 ⟨0,0,0⟩) e.1 ∧
    r.right0=localCorner (fs.getD r.face0 ⟨0,0,0⟩) e.2 ∧
    r.left1=localCorner (fs.getD r.face1 ⟨0,0,0⟩) e.1 ∧
    r.right1=localCorner (fs.getD r.face1 ⟨0,0,0⟩) e.2 := by
  unfold makeEdge at h
  split at h
  next i j hi =>
    cases Option.some.inj h
    exact ⟨hi,rfl,rfl,rfl,rfl⟩
  next => simp at h

/-- Every stored local endpoint is exactly the rational point of its global
edge label; the two stored face indices exhaust the actual incidence filter. -/
theorem makeEdge_endpoint_geometry (vs : List Q3) (fs : List FacetLabel)
    (e : EdgeLabel) (r : MaskAdapter.Edge) (h : makeEdge fs e=some r) :
    r.face0<fs.length ∧ r.face1<fs.length ∧ incident fs e=[r.face0,r.face1] ∧
    spatialCorner (labelTriangle vs (fs.getD r.face0 ⟨0,0,0⟩)) r.left0=pointAt vs e.1 ∧
    spatialCorner (labelTriangle vs (fs.getD r.face0 ⟨0,0,0⟩)) r.right0=pointAt vs e.2 ∧
    spatialCorner (labelTriangle vs (fs.getD r.face1 ⟨0,0,0⟩)) r.left1=pointAt vs e.1 ∧
    spatialCorner (labelTriangle vs (fs.getD r.face1 ⟨0,0,0⟩)) r.right1=pointAt vs e.2 := by
  obtain ⟨hi,h0,h1,h2,h3⟩ := makeEdge_exact fs e r h
  have hm0 := (mem_incident_iff fs e r.face0).mp (by rw [hi]; simp)
  have hm1 := (mem_incident_iff fs e r.face1).mp (by rw [hi]; simp)
  refine ⟨hm0.1,hm1.1,hi,?_,?_,?_,?_⟩
  · rw [h0]
    exact localCorner_correct vs _ e.1 hm0.2.1
  · rw [h1]
    exact localCorner_correct vs _ e.2 hm0.2.2
  · rw [h2]
    exact localCorner_correct vs _ e.1 hm1.2.1
  · rw [h3]
    exact localCorner_correct vs _ e.2 hm1.2.2

/-- The exact partial map preserves each original index, without hidden
permutations or omissions when it succeeds. -/
theorem mapPartial_index {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
    (hx : α) (hy : β) (h : mapPartial f xs=some ys) (i : Nat) (hi : i<xs.length) :
    f (xs.getD i hx)=some (ys.getD i hy) := by
  induction xs generalizing ys i with
  | nil => simp at hi
  | cons x xs ih =>
    unfold mapPartial at h
    obtain ⟨y,hfy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest,hr,h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    cases i with
    | zero => simpa using hfy
    | succ i =>
      simpa only [List.getD_cons_succ] using ih rest hr i (by simpa using hi)

/-- All components of the mesh accepted from actual parsed data, with the
computed hull and the exact label-to-edge map exposed as consequences. -/
theorem meshFromData_decomposition (d : Data) (m : MaskAdapter.Mesh)
    (h : meshFromData d=some m) :
    hullFacets (points d)=some (faceLabels d) ∧
    m.faces=d.faces.map (spatialFace (points d)) ∧
    mapPartial (makeEdge (faceLabels d)) (edgeLabels (faceLabels d))=some m.edges ∧
    MaskAdapter.MeshValid m := by
  have hv := meshFromData_valid d m h
  unfold meshFromData at h
  obtain ⟨fs,hfs,h⟩ := Option.bind_eq_some_iff.mp h
  try dsimp at h
  split at h
  next hs =>
    obtain ⟨es,hes,h⟩ := Option.bind_eq_some_iff.mp h
    try dsimp at h
    split at h
    next =>
      cases Option.some.inj h
      rw [hs.1] at hfs hes
      exact ⟨hfs,rfl,hes,hv⟩
    next => simp at h
  next => simp at h

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem liftQ_injective (a b : Q3) (h : liftQ (K:=K) a=liftQ b) : a=b := by
  have hx := PlaneRigidity.embed_injective a.x b.x (congrArg Point3.x h)
  have hy := PlaneRigidity.embed_injective a.y b.y (congrArg Point3.y h)
  have hz := PlaneRigidity.embed_injective a.z b.z (congrArg Point3.z h)
  cases a
  cases b
  simp_all

theorem pointAt_index_injective (vs : List Q3) (hn : vs.Nodup) (i j : Nat)
    (hi : i<vs.length) (hj : j<vs.length) (he : pointAt vs i=pointAt vs j) : i=j :=
  (List.Nodup.getD_inj hi hj hn).mp he

/-- For a listed original vertex, ordinary containment in a returned triangular
facet is equivalent to being one of that facet's literal corner labels. -/
theorem vertex_in_facet_iff_contains (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) (f : FacetLabel) (hf : f∈fs)
    (v : Nat) (hv : v<vs.length) :
    InTriangle (liftQ (K:=K) (pointAt vs f.a)) (liftQ (pointAt vs f.b))
      (liftQ (pointAt vs f.c)) (liftQ (pointAt vs v)) ↔ containsVertex f v=true := by
  have hc := (mem_candidates _ f).mp ((hullFacets_membership vs fs hscan f).mp hf).1
  have hn := (hullFacets_input_checks vs fs hscan).1.2
  constructor
  · intro hp
    have he := hullFacets_listed_extreme (K:=K) vs fs hscan _ (pointAt_mem vs v hv)
    have hh := extreme_in_returned_triangle_corner vs fs hscan f hf _ he hp
    simp only [containsVertex,decide_eq_true_eq]
    rcases hh with hh | hh | hh
    · exact Or.inl (pointAt_index_injective vs hn v f.a hv (by omega) (liftQ_injective _ _ hh))
    · exact Or.inr (Or.inl (pointAt_index_injective vs hn v f.b hv (by omega) (liftQ_injective _ _ hh)))
    · exact Or.inr (Or.inr (pointAt_index_injective vs hn v f.c hv (by omega) (liftQ_injective _ _ hh)))
  · intro hp
    have hh : v=f.a ∨ v=f.b ∨ v=f.c := by simpa [containsVertex] using hp
    apply (triangle_hull_iff_barycentric _ _ _ _).mp
    apply Hull.point
    rcases hh with hh | hh | hh
    · exact Or.inl (by rw [hh])
    · exact Or.inr (Or.inl (by rw [hh]))
    · exact Or.inr (Or.inr (by rw [hh]))

/-- The actual incidence list is exactly geometric endpoint containment in
returned facets, for every actual sorted edge label. -/
theorem incident_iff_geometric (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) (e : EdgeLabel) (he : e∈edgeLabels fs)
    (i : Nat) (hi : i<fs.length) :
    i∈incident fs e ↔
      InTriangle (liftQ (K:=K) (pointAt vs (fs.getD i ⟨0,0,0⟩).a))
        (liftQ (pointAt vs (fs.getD i ⟨0,0,0⟩).b))
        (liftQ (pointAt vs (fs.getD i ⟨0,0,0⟩).c)) (liftQ (pointAt vs e.1)) ∧
      InTriangle (liftQ (K:=K) (pointAt vs (fs.getD i ⟨0,0,0⟩).a))
        (liftQ (pointAt vs (fs.getD i ⟨0,0,0⟩).b))
        (liftQ (pointAt vs (fs.getD i ⟨0,0,0⟩).c)) (liftQ (pointAt vs e.2)) := by
  have hf : fs.getD i ⟨0,0,0⟩∈fs := by
    rw [←List.getElem_eq_getD (h:=hi)]
    exact List.getElem_mem hi
  have hb := edgeLabels_bounds vs fs hscan e he
  rw [vertex_in_facet_iff_contains vs fs hscan _ hf e.1 (by omega),
    vertex_in_facet_iff_contains vs fs hscan _ hf e.2 hb.2,mem_incident_iff]
  simp [hi]

end ConvexUnfolding.HullEdgeIncidence
