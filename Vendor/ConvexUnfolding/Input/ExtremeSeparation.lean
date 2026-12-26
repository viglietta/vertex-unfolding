module

public import ConvexUnfolding.Input.FiniteSeparation

/-!
# Extreme points of finite hulls are strictly exposed

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0

The ordinary strict-segment definition of extremality excludes the point from
the hull of the other generators. Applying the constructed finite separation
theorem to translated generators gives a strict exposing normal.
-/

@[expose] public section
namespace ConvexUnfolding.ExtremeSeparation

open Lean.Grind Std RationalArea SupportingFaces FiniteHullGenerators
  RationalTriangleTransfer BinaryTarget ExtremeHull HullVertices HullDimension
  FiniteSeparation
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Affine maps preserve the independent convex-combination hull. -/
theorem hull_affine_map (S T : Point3 K → Prop) (f : Point3 K → Point3 K)
    (hf : ∀p q a b, a+b=1 → f (mix a b p q)=mix a b (f p) (f q))
    (hS : ∀p, S p → T (f p)) (p : Point3 K) (hp : Hull S p) :
    Hull T (f p) := by
  induction hp with
  | point h => exact Hull.point (hS _ h)
  | @combine p q a b ha hb hs hp hq ihp ihq =>
    rw [hf p q a b hs]
    exact Hull.combine ha hb hs ihp ihq

theorem sub_sub_cancel (v q : Point3 K) : fieldSub v (fieldSub v q)=q := by
  apply point_ext <;> unfold fieldSub <;> grind

theorem sub_zero (v : Point3 K) : fieldSub v fieldZero=v := by
  apply point_ext <;> unfold fieldSub fieldZero <;> grind

/-- Extremality alone excludes a convex decomposition using only other
generators; no supporting-plane or scan hypothesis is used. -/
theorem extreme_not_deleted_hull (S : Point3 K → Prop) (v : Point3 K)
    (he : Extreme (Hull S) v) : ¬Hull (fun q => S q ∧ q≠v) v := by
  intro hd
  have hsub (q : Point3 K) (hq : Hull (fun p => S p ∧ p≠v) q) : Hull S q :=
    hull_mono _ _ (fun _ h => h.1) q hq
  have he' : Extreme (Hull (fun q => S q ∧ q≠v)) v := by
    refine ⟨hd,?_⟩
    intro p q a b hp hq ha hb hs hm
    exact he.2 p q a b (hsub p hp) (hsub q hq) ha hb hs hm
  exact (extreme_hull_generator _ v hd he').2 rfl

/-- Every ordinary extreme point of a finite hull admits a functional strictly
larger there than at every other original generator. -/
theorem extreme_strict_support (xs : List (Point3 K)) (v : Point3 K)
    (he : Extreme (Hull (fun q => q∈xs)) v) :
    ∃n : Point3 K, ∀q, q∈xs → q≠v → dot n q<dot n v := by
  classical
  let others := xs.filter (fun q => decide (q≠v))
  let differences := others.map (fieldSub v)
  have h0 : ¬Hull (fun p => p∈differences) fieldZero := by
    intro hz
    have hm : Hull (fun q => q∈xs ∧ q≠v) (fieldSub v fieldZero) := by
      apply hull_affine_map (fun p => p∈differences) (fun q => q∈xs ∧ q≠v)
        (fieldSub v) ?_ ?_ fieldZero hz
      · intro p q a b hs
        apply point_ext <;> unfold fieldSub mix <;> grind
      · intro p hp
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        rw [sub_sub_cancel]
        simpa only [others,List.mem_filter,decide_eq_true_eq] using hq
    rw [sub_zero] at hm
    exact extreme_not_deleted_hull _ v he hm
  obtain ⟨n,hn⟩ := finite_strict_separation differences h0
  refine ⟨n,?_⟩
  intro q hq hne
  have hqd : fieldSub v q∈differences := by
    apply List.mem_map.mpr
    exact ⟨q,by simp [others,hq,hne],rfl⟩
  have hh := hn (fieldSub v q) hqd
  rw [dot_fieldSub] at hh
  grind

theorem fullDimensional_other (S : Point3 K → Prop) (h : FullDimensional S)
    (v : Point3 K) : ∃q, S q ∧ q≠v := by
  have hn : (axisX : Point3 K)≠fieldZero := by
    intro he
    have hh := congrArg Point3.x he
    simp only [axisX,fieldZero] at hh
    grind
  obtain ⟨q,hq,hne⟩ := fullDimensional_not_in_plane S h axisX v hn
  refine ⟨q,hq,?_⟩
  intro he
  subst q
  apply hne
  unfold dot fieldSub
  grind

/-- The only point of a singleton's convex hull is that singleton. -/
theorem hull_singleton (v p : Point3 K) (hp : Hull (fun q => q=v) p) : p=v := by
  induction hp with
  | point h => exact h
  | @combine p q a b ha hb hs hp hq ihp ihq =>
    rw [ihp,ihq]
    apply point_ext <;> unfold mix <;> grind

/-- In full dimension the strict exposing normal is nonzero and its entire
exposed hull face is exactly the original extreme point. -/
theorem extreme_strictly_exposed (xs : List (Point3 K))
    (hfull : FullDimensional (fun q => q∈xs)) (v : Point3 K)
    (he : Extreme (Hull (fun q => q∈xs)) v) :
    ∃n : Point3 K, n≠fieldZero ∧
      (∀q, q∈xs → dot n q≤dot n v) ∧
      (∀q, q∈xs → q≠v → dot n q<dot n v) ∧
      ∀p, Exposed (fun q => q∈xs) n (dot n v) p ↔ p=v := by
  have hv := extreme_hull_generator _ v he.1 he
  obtain ⟨n,hn⟩ := extreme_strict_support xs v he
  obtain ⟨q,hq,hqv⟩ := fullDimensional_other _ hfull v
  have hn0 : n≠fieldZero := by
    intro hzero
    have hh := hn q hq hqv
    rw [hzero] at hh
    unfold dot fieldZero at hh
    grind
  have hs (q : Point3 K) (hq : q∈xs) : dot n q≤dot n v := by
    by_cases hqv : q=v
    · rw [hqv]
      exact Std.le_refl _
    · exact Preorder.le_of_lt (hn q hq hqv)
  refine ⟨n,hn0,hs,hn,?_⟩
  intro p
  constructor
  · rintro ⟨hp,hd⟩
    have hh := hull_on_support (fun q => q∈xs) n (dot n v) hs p hp hd
    apply hull_singleton v p
    apply hull_mono _ _ ?_ p hh
    intro q hq
    by_cases hqv : q=v
    · exact hqv
    · have hlt := hn q hq.1 hqv
      have heq := hq.2
      grind
  · intro heq
    subst p
    exact ⟨Hull.point hv,rfl⟩

end ConvexUnfolding.ExtremeSeparation
