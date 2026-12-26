module

public import ConvexUnfolding.Input.ExposedSegments

/-!
# Promoting a finite supporting plane through a generator

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0

A supporting plane through a point of a full-dimensional finite set can be
rotated, at most twice, until it contains two further noncollinear generators.
All hypotheses concern the independent finite point set and ordinary field
geometry. No successful hull scan, facet list, or supporting-face oracle is
assumed.
-/

@[expose] public section
namespace ConvexUnfolding.Promotion

open Lean.Grind Std RationalArea SupportingFaces FiniteHullGenerators
  RationalTriangleTransfer BinaryTarget ExtremeHull HullVertices HullDimension
  TriangleEdges FinitePlanePerturb ExposedSegments
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def score (n v p : Point3 K) : K := dot n (fieldSub p v)

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem score_self (n v : Point3 K) : score n v v=0 := by
  unfold score dot fieldSub
  grind

theorem score_add_scale (n m v p : Point3 K) (t : K) :
    score (fieldAdd n (fieldScale t m)) v p=score n v p+t*score m v p := by
  unfold score
  rw [dot_fieldAdd,dot_fieldScale]

theorem score_zero_iff (n v p : Point3 K) : score n v p=0 ↔ dot n p=dot n v := by
  unfold score
  rw [dot_fieldSub]
  grind

/-- A nonzero perpendicular direction exists even when the input direction
itself vanishes. This is an explicit coordinate construction. -/
theorem perpendicular (u : Point3 K) :
    ∃m : Point3 K, m≠fieldZero ∧ dot m u=0 := by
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

/-- Choose the sign of a nonzero tangent so that an actual finite generator
has positive slope. Every orthogonality equation is preserved. -/
theorem positive_orientation (xs : List (Point3 K))
    (hfull : FullDimensional (fun p => p∈xs)) (v m : Point3 K)
    (hm : m≠fieldZero) :
    ∃M : Point3 K, (∀u, dot m u=0 → dot M u=0) ∧
      ∃q, q∈xs ∧ 0<score M v q := by
  obtain ⟨q,hq,hne⟩ := fullDimensional_not_in_plane _ hfull m v hm
  by_cases hp : 0<score m v q
  · exact ⟨m,fun _ h=>h,q,hq,hp⟩
  · refine ⟨fieldScale (-1) m,?_,q,hq,?_⟩
    · intro u hu
      rw [dot_fieldScale,hu]
      grind
    · unfold score at *
      rw [dot_fieldScale]
      grind

/-- A first-contact rotation preserves every old contact. A direction outside
the old plane, on which the tangent vanishes, proves the new normal is nonzero. -/
theorem rotate_support (xs : List (Point3 K)) (v n m c : Point3 K)
    (hs : ∀q, q∈xs → score n v q≤0)
    (hnc : score n v c≠0) (hmc : score m v c=0)
    (hz : ∀q, q∈xs → score n v q=0 → score m v q=0)
    (hpos : ∃q, q∈xs ∧ 0<score m v q) :
    ∃N : Point3 K, N≠fieldZero ∧ (∀q, q∈xs → score N v q≤0) ∧
      (∀q, q∈xs → score n v q=0 → score N v q=0) ∧
      ∃q, q∈xs ∧ 0<score m v q ∧ score N v q=0 := by
  obtain ⟨t,ht,hbound,q,hq,hqt,hqzero⟩ := rotate_to_contact xs
    (score n v) (score m v) hs
    (by
      intro p hp hpositive
      have hs0 := hs p hp
      have hne : score n v p≠0 := by
        intro he
        have hm0 := hz p hp he
        grind
      grind)
    hpos
  let N := fieldAdd n (fieldScale t m)
  have hN : N≠fieldZero := by
    intro hzero
    have he := score_add_scale n m v c t
    change score N v c=score n v c+t*score m v c at he
    rw [hzero,hmc] at he
    have hz0 : score (fieldZero (K:=K)) v c=0 := by unfold score dot fieldZero; grind
    rw [hz0] at he
    apply hnc
    grind
  refine ⟨N,hN,?_,?_,q,hq,hqt,?_⟩
  · intro p hp
    change score (fieldAdd n (fieldScale t m)) v p≤0
    rw [score_add_scale]
    exact hbound p hp
  · intro p hp he
    change score (fieldAdd n (fieldScale t m)) v p=0
    rw [score_add_scale,he,hz p hp he]
    grind
  · change score (fieldAdd n (fieldScale t m)) v q=0
    rw [score_add_scale]
    exact hqzero

/-- Once a distinct contact is present, one further finite rotation suffices
to obtain a noncollinear third contact through the original anchor. -/
theorem promote_distinct_contact (xs : List (Point3 K))
    (hfull : FullDimensional (fun p => p∈xs)) (v n a : Point3 K)
    (hn : n≠fieldZero) (hs : ∀q, q∈xs → score n v q≤0)
    (ha : a∈xs) (hva : v≠a) (hna : score n v a=0) :
    ∃N : Point3 K, N≠fieldZero ∧ (∀q, q∈xs → score N v q≤0) ∧
      ∃b, b∈xs ∧ score N v a=0 ∧ score N v b=0 ∧ ¬Collinear v a b := by
  classical
  by_cases hex : ∃b, b∈xs ∧ score n v b=0 ∧ ¬Collinear v a b
  · obtain ⟨b,hb,hnb,hcol⟩ := hex
    exact ⟨n,hn,hs,b,hb,hna,hnb,hcol⟩
  · have htight (p : Point3 K) (hp : p∈xs) (he : score n v p=0) : Collinear v a p := by
      apply Classical.byContradiction
      intro hcol
      exact hex ⟨p,hp,he,hcol⟩
    obtain ⟨c,hc,hnc⟩ := fullDimensional_not_in_plane _ hfull n v hn
    have hnc' : score n v c≠0 := hnc
    have hcolc : ¬Collinear v a c := by
      intro hcol
      have he := collinear_functional v a c n hva hcol ((score_zero_iff n v a).mp hna)
      exact hnc' ((score_zero_iff n v c).mpr he)
    let m0 := fieldCross (fieldSub a v) (fieldSub c v)
    have hm0 : m0≠fieldZero := by
      intro he
      exact hcolc ((collinear_iff_fieldCross_zero v a c).mpr he)
    obtain ⟨m,horth,hpos⟩ := positive_orientation xs hfull v m0 hm0
    have hma : score m v a=0 := horth _ (cross_dot_left _ _)
    have hmc : score m v c=0 := horth _ (cross_dot_right _ _)
    have hz (p : Point3 K) (hp : p∈xs) (he : score n v p=0) : score m v p=0 := by
      apply (score_zero_iff m v p).mpr
      exact collinear_functional v a p m hva (htight p hp he) ((score_zero_iff m v a).mp hma)
    obtain ⟨N,hN,hNs,hkeep,b,hb,hbm,hNb⟩ := rotate_support xs v n m c hs hnc' hmc hz hpos
    have hcolb : ¬Collinear v a b := by
      intro hcol
      have he := collinear_functional v a b m hva hcol ((score_zero_iff m v a).mp hma)
      have hz := (score_zero_iff m v b).mpr he
      grind
    exact ⟨N,hN,hNs,b,hb,hkeep a ha hna,hNb,hcolb⟩

/-- Every nonzero supporting plane of a full-dimensional finite set can be
promoted through its anchor to a supporting plane with three noncollinear
generator contacts. The theorem does not assume a successful hull algorithm. -/
theorem supporting_plane_promotes (xs : List (Point3 K))
    (hfull : FullDimensional (fun p => p∈xs)) (v n : Point3 K)
    (_hv : v∈xs) (hn : n≠fieldZero)
    (hs : ∀q, q∈xs → dot n q≤dot n v) :
    ∃N : Point3 K, N≠fieldZero ∧ (∀q, q∈xs → dot N q≤dot N v) ∧
      ∃a b, a∈xs ∧ b∈xs ∧ dot N a=dot N v ∧ dot N b=dot N v ∧ ¬Collinear v a b := by
  classical
  have hs0 (q : Point3 K) (hq : q∈xs) : score n v q≤0 := by
    have hh := hs q hq
    unfold score
    rw [dot_fieldSub]
    grind
  have hfirst : ∃N : Point3 K, N≠fieldZero ∧ (∀q, q∈xs → score N v q≤0) ∧
      ∃a, a∈xs ∧ v≠a ∧ score N v a=0 := by
    by_cases hex : ∃a, a∈xs ∧ v≠a ∧ score n v a=0
    · exact ⟨n,hn,hs0,hex⟩
    · obtain ⟨c,hc,hnc⟩ := fullDimensional_not_in_plane _ hfull n v hn
      obtain ⟨m0,hm0,hm0c⟩ := perpendicular (fieldSub c v)
      obtain ⟨m,horth,hpos⟩ := positive_orientation xs hfull v m0 hm0
      have hmc : score m v c=0 := horth _ hm0c
      have hz (p : Point3 K) (hp : p∈xs) (he : score n v p=0) : score m v p=0 := by
        have hpv : p=v := by
          apply Classical.byContradiction
          intro hne
          exact hex ⟨p,hp,Ne.symm hne,he⟩
        rw [hpv]
        exact score_self m v
      obtain ⟨N,hN,hNs,_,a,ha,ham,hNa⟩ := rotate_support xs v n m c hs0 hnc hmc hz hpos
      have hva : v≠a := by
        intro he
        rw [←he,score_self] at ham
        grind
      exact ⟨N,hN,hNs,a,ha,hva,hNa⟩
  obtain ⟨n',hn',hs',a,ha,hva,hna⟩ := hfirst
  obtain ⟨N,hN,hNs,b,hb,hNa,hNb,hcol⟩ :=
    promote_distinct_contact xs hfull v n' a hn' hs' ha hva hna
  refine ⟨N,hN,?_,a,b,ha,hb,(score_zero_iff N v a).mp hNa,(score_zero_iff N v b).mp hNb,hcol⟩
  intro q hq
  have hh := hNs q hq
  unfold score at hh
  rw [dot_fieldSub] at hh
  grind

end ConvexUnfolding.Promotion
