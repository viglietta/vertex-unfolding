module

public import ConvexUnfolding.Input.SimplicialFaces
public import ConvexUnfolding.Input.Promotion

/-!
# Exact validity converse for the literal finite hull scan

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0

Independent full dimension, ordinary extreme generators and triangular
supporting faces imply success of every literal hull-scan check. In particular,
coverage of every input vertex is derived from finite separation and promotion,
not supplied as a successful-enumeration premise.
-/

@[expose] public section
namespace ConvexUnfolding.HullValidationConverse

open Lean.Grind Std RationalArea SupportingFaces FiniteHullGenerators
  RationalTriangleTransfer BinaryTarget ExtremeHull HullVertices HullDimension
  TriangleEdges ExposedSegments ExposedEdgeSoundness ExposedEdgeCompleteness
  HullEdgeIncidence HullDimensionConverse HullFacetUniqueness
  ExtremeSeparation SimplicialFaces Promotion
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Every ordinary extreme point of a full-dimensional finite hull belongs
to a two-dimensional supporting face containing original generators.
There is no premise about any hull algorithm. -/
theorem extreme_in_supporting_face (xs : List (Point3 K))
    (hfull : FullDimensional (fun p => p∈xs)) (v : Point3 K)
    (he : Extreme (Hull (fun p => p∈xs)) v) :
    ∃n : Point3 K, n≠fieldZero ∧ (∀q, q∈xs → dot n q≤dot n v) ∧
      ∃a b, a∈xs ∧ b∈xs ∧ dot n a=dot n v ∧ dot n b=dot n v ∧ ¬Collinear v a b := by
  have hv := extreme_hull_generator _ v he.1 he
  obtain ⟨n,hn,hs,_,_⟩ := extreme_strictly_exposed xs hfull v he
  exact supporting_plane_promotes xs hfull v n hv hn hs

theorem lifted_list_set (vs : List Q3) :
    (fun p : Point3 K => p∈vs.map liftQ)=VertexSet vs := by
  funext p
  apply propext
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact vertexSet_of_mem vs q hq
  · intro hp
    obtain ⟨q,hq,rfl⟩ := (vertexSet_iff vs p).mp hp
    exact List.mem_map.mpr ⟨q,hq,rfl⟩

/-- Every input vertex is covered by an actual sorted supporting candidate,
derived from independent extreme-point and dimension hypotheses. -/
theorem vertex_in_supporting_candidate (vs : List Q3) (hnd : vs.Nodup)
    (hfull : FullDimensional (VertexSet (K:=K) vs))
    (hext : ExtremeGenerators (VertexSet (K:=K) vs)) (i : Nat) (hi : i<vs.length) :
    ∃f, f∈candidates vs.length ∧ supporting vs f=true ∧ containsVertex f i=true := by
  let q := pointAt vs i
  have hq : q∈vs := pointAt_mem vs i hi
  let xs : List (Point3 K) := vs.map liftQ
  have hset : (fun p => p∈xs)=VertexSet vs := lifted_list_set vs
  have hfull' : FullDimensional (fun p => p∈xs) := by rw [hset]; exact hfull
  have he : Extreme (Hull (fun p => p∈xs)) (liftQ q) := by
    rw [hset]
    exact hext _ (vertexSet_of_mem vs q hq)
  obtain ⟨n,hn,hs,a,b,ha,hb,hna,hnb,hnc⟩ := extreme_in_supporting_face xs hfull' (liftQ q) he
  obtain ⟨qa,hqa,rfl⟩ := List.mem_map.mp ha
  obtain ⟨qb,hqb,rfl⟩ := List.mem_map.mp hb
  have hncQ : ¬Collinear (supportPoint q) (supportPoint qa) (supportPoint qb) :=
    fun h => hnc ((collinear_lift (K:=K) _ _ _).mpr h)
  let P : Q3 → Prop := fun p => p=q ∨ p=qa ∨ p=qb
  obtain ⟨f,hf,hfa,hfb,hfc,hfnc⟩ := sorted_noncollinear_candidate vs P q qa qb hq hqa hqb
    (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hncQ
  have hplane (p : Q3) (hp : P p) : dot n (liftQ p)=dot n (liftQ q) := by
    rcases hp with rfl | rfl | rfl
    · rfl
    · exact hna
    · exact hnb
  have hsupport : supporting vs f=true :=
    supporting_of_field_plane vs f n (dot n (liftQ q)) hn
      (fun p hp => hs _ (List.mem_map.mpr ⟨p,hp,rfl⟩))
      (hplane _ hfa) (hplane _ hfb) (hplane _ hfc) hfnc
  have hd := noncollinear_distinct (supportPoint (pointAt vs f.a))
    (supportPoint (pointAt vs f.b)) (supportPoint (pointAt vs f.c)) hfnc
  have hab : pointAt vs f.a≠pointAt vs f.b := fun h => hd.1 (congrArg supportPoint h)
  have hac : pointAt vs f.a≠pointAt vs f.c := fun h => hd.2.1 (congrArg supportPoint h)
  have hbc : pointAt vs f.b≠pointAt vs f.c := fun h => hd.2.2 (congrArg supportPoint h)
  have hqm : q=pointAt vs f.a ∨ q=pointAt vs f.b ∨ q=pointAt vs f.c :=
    three_members_any [q,qa,qb] rfl (pointAt vs f.a) (pointAt vs f.b) (pointAt vs f.c) q
      hab hac hbc
      (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hfa)
      (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hfb)
      (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hfc)
      (by simp)
  have hbnd := (mem_candidates _ f).mp hf
  refine ⟨f,hf,hsupport,?_⟩
  simp only [containsVertex,decide_eq_true_eq]
  rcases hqm with h | h | h
  · exact Or.inl (pointAt_index_injective vs hnd i f.a hi (by omega) h)
  · exact Or.inr (Or.inl (pointAt_index_injective vs hnd i f.b hi (by omega) h))
  · exact Or.inr (Or.inr (pointAt_index_injective vs hnd i f.c hi hbnd.2.2 h))

/-- Independent simplicial finite-hull validity implies success of the actual
full supporting-triple scan, with its literal zero and coverage tests. -/
theorem hullFacets_of_simplicialHull (vs : List Q3) (h : SimplicialHull (K:=K) vs) :
    hullFacets vs=some ((candidates vs.length).filter (supporting vs)) := by
  obtain ⟨hnd,hfull,hext,htri⟩ := h
  have hlen := fullDimensional_length vs hfull
  have hdim := fullDimension_of_fullDimensional vs hnd hfull
  have hzeros : ((candidates vs.length).filter (supporting vs)).all (exactlyThreeZeros vs)=true := by
    apply List.all_eq_true.mpr
    intro f hf
    obtain ⟨hfc,hfs⟩ := List.mem_filter.mp hf
    exact candidate_exactlyThreeZeros vs hnd hext htri f hfc hfs
  have hused : (List.range vs.length).all (fun i =>
      ((candidates vs.length).filter (supporting vs)).any (fun f => containsVertex f i))=true := by
    apply List.all_eq_true.mpr
    intro i hi
    obtain ⟨f,hf,hs,hc⟩ := vertex_in_supporting_candidate vs hnd hfull hext i (List.mem_range.mp hi)
    exact List.any_eq_true.mpr ⟨f,List.mem_filter.mpr ⟨hf,hs⟩,hc⟩
  have hfirst : (decide (4≤vs.length ∧ vs.Nodup) && fullDimension vs)=true := by
    simp [hlen,hnd,hdim]
  simp only [hullFacets,hfirst,ite_true,hzeros,hused,Bool.true_and]

/-- The accepted hull already has the independent geometric validity
properties, including all two-dimensional supporting faces. -/
theorem simplicialHull_of_hullFacets (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) : SimplicialHull (K:=K) vs := by
  have hchecks := hullFacets_input_checks vs fs hscan
  refine ⟨hchecks.1.2,hullFacets_fullDimensional vs fs hscan,?_,?_⟩
  · intro p hp
    exact (hullFacets_extreme_iff_listed vs fs hscan p).mpr hp
  · intro n d hn hs h2
    obtain ⟨p,q,r,hp,hq,hr,hnc⟩ := h2
    obtain ⟨f,hf,hface⟩ := hullFacets_complete_over_field vs fs hscan n d hn
      (fun v hv => hs _ (vertexSet_of_mem vs v hv)) p q r hp hq hr hnc
    refine ⟨liftQ (pointAt vs f.a),liftQ (pointAt vs f.b),liftQ (pointAt vs f.c),?_,hface⟩
    intro hh
    exact hullFacets_noncollinear vs fs hscan f hf ((collinear_lift (K:=K) _ _ _).mp hh)

/-- Exact hull-validator correctness for independent full-dimensional,
duplicate-free simplicial finite convex hulls over any ordered field. -/
theorem hullFacets_nonempty_iff (vs : List Q3) :
    (∃fs, hullFacets vs=some fs) ↔ SimplicialHull (K:=K) vs := by
  constructor
  · rintro ⟨fs,hfs⟩
    exact simplicialHull_of_hullFacets vs fs hfs
  · intro h
    exact ⟨_,hullFacets_of_simplicialHull vs h⟩

end ConvexUnfolding.HullValidationConverse
