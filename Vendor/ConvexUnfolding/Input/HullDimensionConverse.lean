module

public import ConvexUnfolding.Input.MeshHullGeometry

/-!
# Completeness of the actual affine-dimension scan

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
-/

@[expose] public section
namespace ConvexUnfolding.HullDimensionConverse

open Lean.Grind Std RationalArea SupportingFaces FiniteHullGenerators
  RationalTriangleTransfer BinaryTarget ExtremeHull HullVertices HullDimension
  TriangleEdges ExposedSegments ExposedEdgeSoundness ExposedEdgeCompleteness
  HullEdgeIncidence MeshHullGeometry
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Four affinely independent points are pairwise distinct. -/
theorem independentFour_distinct (a b c d : Point3 K) (h : IndependentFour a b c d) :
    a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro he <;> apply h <;>
    change dot (fieldCross (fieldSub b a) (fieldSub c a)) (fieldSub d a)=0 <;>
    rw [he] <;> unfold dot fieldCross fieldSub <;> grind

/-- A finite full-dimensional generator list necessarily has at least four entries. -/
theorem fullDimensional_length (vs : List Q3) (h : FullDimensional (VertexSet (K:=K) vs)) :
    4≤vs.length := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hi⟩ := h
  obtain ⟨qa,hqa,rfl⟩ := (vertexSet_iff vs a).mp ha
  obtain ⟨qb,hqb,rfl⟩ := (vertexSet_iff vs b).mp hb
  obtain ⟨qc,hqc,rfl⟩ := (vertexSet_iff vs c).mp hc
  obtain ⟨qd,hqd,rfl⟩ := (vertexSet_iff vs d).mp hd
  have hs := independentFour_distinct _ _ _ _ hi
  have hab : qa≠qb := by intro he; apply hs.1; rw [he]
  have hac : qa≠qc := by intro he; apply hs.2.1; rw [he]
  have had : qa≠qd := by intro he; apply hs.2.2.1; rw [he]
  have hbc : qb≠qc := by intro he; apply hs.2.2.2.1; rw [he]
  have hbd : qb≠qd := by intro he; apply hs.2.2.2.2.1; rw [he]
  have hcd : qc≠qd := by intro he; apply hs.2.2.2.2.2; rw [he]
  have hn : [qa,qb,qc,qd].Nodup := by simp [hab,hac,had,hbc,hbd,hcd]
  have hsub : [qa,qb,qc,qd]⊆vs := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> assumption
  simpa using hn.length_le_of_subset hsub

/-- There is a nonzero normal orthogonal to any single direction. -/
theorem nonzero_orthogonal (u : Point3 K) :
    ∃n : Point3 K, n≠fieldZero ∧ dot n u=0 := by
  by_cases hx : u.x=0
  · refine ⟨⟨1,0,0⟩,?_,?_⟩
    · intro h
      have hh := congrArg Point3.x h
      change (1:K)=0 at hh
      grind
    · unfold dot
      grind
  · refine ⟨⟨-u.y,u.x,0⟩,?_,?_⟩
    · intro h
      have hh := congrArg Point3.y h
      exact hx hh
    · unfold dot
      grind

/-- Full independent affine dimension forces the actual first-pair/cross-score
scan to succeed. No successful scan or chosen candidate is an assumption. -/
theorem fullDimension_of_fullDimensional (vs : List Q3) (hn : vs.Nodup)
    (hfull : FullDimensional (VertexSet (K:=K) vs)) : fullDimension vs=true := by
  classical
  have hlen := fullDimensional_length vs hfull
  cases vs with
  | nil => simp at hlen
  | cons a vs =>
    cases vs with
    | nil => simp at hlen
    | cons b rest =>
      have hab : a≠b := by
        have hh := (List.nodup_cons.mp hn).1
        intro he
        apply hh
        simp [he]
      have hab' : liftQ (K:=K) a≠liftQ b := fun h => hab (liftQ_injective _ _ h)
      obtain ⟨n,hn,hnu⟩ := nonzero_orthogonal (fieldSub (liftQ (K:=K) b) (liftQ a))
      obtain ⟨p,hp,hpn⟩ := fullDimensional_not_in_plane _ hfull n (liftQ a) hn
      obtain ⟨q,hq,rfl⟩ := (vertexSet_iff (a::b::rest) p).mp hp
      have hnc : ¬Collinear (liftQ (K:=K) a) (liftQ b) (liftQ q) := by
        intro hc
        have hh := collinear_functional (liftQ a) (liftQ b) (liftQ q) n hab' hc (by
          rw [dot_fieldSub] at hnu
          grind)
        apply hpn
        rw [dot_fieldSub,hh]
        grind
      have hqra : q≠a := by
        intro he
        apply hnc
        rw [he]
        unfold Collinear
        grind
      have hqrb : q≠b := by
        intro he
        apply hnc
        rw [he]
        unfold Collinear
        grind
      have hqr : q∈rest := by
        simp only [List.mem_cons] at hq
        rcases hq with hq | hq | hq
        · exact False.elim (hqra hq)
        · exact False.elim (hqrb hq)
        · exact hq
      have hncQ : ¬Collinear (supportPoint a) (supportPoint b) (supportPoint q) :=
        fun h => hnc ((collinear_lift (K:=K) _ _ _).mpr h)
      have hqtest : sq3 (cross3 (sub3 b a) (sub3 q a))≠0 := noncollinear_cross_sq _ _ _ hncQ
      change (match rest.find? (fun p => decide (sq3 (cross3 (sub3 b a) (sub3 p a))≠0)) with
        | none => false
        | some v => (a::b::rest).any (fun p => decide (dot3 (cross3 (sub3 b a) (sub3 v a)) (sub3 p a)≠0)))=true
      split
      next hfind =>
        have hh := (List.find?_eq_none.mp hfind) q hqr
        have ht : decide (sq3 (cross3 (sub3 b a) (sub3 q a))≠0)=true := by simp [hqtest]
        exact False.elim (hh ht)
      next v hfind =>
        have hvtest : sq3 (cross3 (sub3 b a) (sub3 v a))≠0 := by
          simpa using List.find?_some hfind
        let nv : Point3 K := fieldCross (fieldSub (liftQ b) (liftQ a)) (fieldSub (liftQ v) (liftQ a))
        have hnv : nv≠fieldZero := by
          intro hzero
          have hlift : liftQ (K:=K) (cross3 (sub3 b a) (sub3 v a))=fieldZero := by
            simpa only [nv,fieldSub_liftQ,fieldCross_liftQ] using hzero
          have hs : embed (K:=K) (sq3 (cross3 (sub3 b a) (sub3 v a)))=0 := by
            unfold sq3
            rw [←dot_liftQ]
            rw [hlift]
            unfold dot fieldZero
            grind
          exact hvtest ((embed_eq_zero _).mp hs)
        obtain ⟨w,hw,hwneq⟩ := fullDimensional_not_in_plane _ hfull nv (liftQ a) hnv
        obtain ⟨wq,hwq,rfl⟩ := (vertexSet_iff (a::b::rest) w).mp hw
        apply List.any_eq_true.mpr
        refine ⟨wq,hwq,?_⟩
        simp only [decide_eq_true_eq]
        intro hz
        apply hwneq
        dsimp [nv]
        rw [fieldSub_liftQ,fieldSub_liftQ,fieldSub_liftQ,fieldCross_liftQ,dot_liftQ,hz,embed_zero]

/-- Exact interpretation of the literal affine-dimension test on a duplicate-free
list with at least two entries. -/
theorem fullDimension_iff_fullDimensional (vs : List Q3) (hn : vs.Nodup)
    (hlen : 2≤vs.length) :
    fullDimension vs=true ↔ FullDimensional (VertexSet (K:=K) vs) :=
  ⟨fullDimension_gives_independent vs hlen,fullDimension_of_fullDimensional vs hn⟩

end ConvexUnfolding.HullDimensionConverse
