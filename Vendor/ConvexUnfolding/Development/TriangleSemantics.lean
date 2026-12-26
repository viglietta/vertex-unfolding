module

public import Init

/-!
# Ordered-field triangle interiors and exact separating-edge semantics

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Points are pairs of elements of an actual ordered field. An open triangle is
defined by positive barycentric coordinates, independently of the edge tests.
No real-number surrogate, geometric oracle, or complexity-class assumption is
introduced. The results apply in particular to Lean's actual rational field.
-/

@[expose] public section

namespace ConvexUnfolding.TriangleSemantics

open Lean.Grind Std

/-- A point in the affine plane over `K`. -/
abbrev Point (K : Type u) := K × K

/-- An ordered triple of corners. Nondegeneracy and orientation are hypotheses. -/
structure Triangle (K : Type u) where
  a : Point K
  b : Point K
  c : Point K

variable {K : Type u} [Field K]

/-- The signed doubled area of the ordered triangle `a,b,p`. -/
def orient (a b p : Point K) : K :=
  (b.1-a.1)*(p.2-a.2) - (b.2-a.2)*(p.1-a.1)

/-- A three-corner affine combination; the coefficients sum to one in uses. -/
def combination (t : Triangle K) (α β γ : K) : Point K :=
  (α*t.a.1 + β*t.b.1 + γ*t.c.1,
   α*t.a.2 + β*t.b.2 + γ*t.c.2)

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Counterclockwise nondegeneracy of the triangle. -/
def Counterclockwise (t : Triangle K) : Prop := 0 < orient t.a t.b t.c

/-- The open triangle, defined independently by positive barycentric weights. -/
def Interior (t : Triangle K) (p : Point K) : Prop :=
  ∃ α β γ : K, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α+β+γ=1 ∧
    p = combination t α β γ

/-- The closed triangle, defined independently by nonnegative barycentric weights. -/
def Closed (t : Triangle K) (p : Point K) : Prop :=
  ∃ α β γ : K, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α+β+γ=1 ∧
    p = combination t α β γ

/-- The three strict inward oriented-edge inequalities. -/
def StrictEdges (t : Triangle K) (p : Point K) : Prop :=
  0 < orient t.a t.b p ∧ 0 < orient t.b t.c p ∧ 0 < orient t.c t.a p

/-- The three weak inward oriented-edge inequalities. -/
def WeakEdges (t : Triangle K) (p : Point K) : Prop :=
  0 ≤ orient t.a t.b p ∧ 0 ≤ orient t.b t.c p ∧ 0 ≤ orient t.c t.a p

/-- A positive number divided by a positive number is positive. -/
theorem positive_division {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a/b := by
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos ha (Field.IsOrdered.inv_pos_iff.mpr hb)

/-- A nonnegative number divided by a positive number is nonnegative. -/
theorem nonnegative_division {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a/b := by
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_nonneg ha (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hb))

/-- Orientation is affine in the point argument. -/
theorem orient_combination (u v : Point K) (t : Triangle K) (α β γ : K)
    (h : α+β+γ=1) :
    orient u v (combination t α β γ) =
      α*orient u v t.a + β*orient u v t.b + γ*orient u v t.c := by
  unfold orient combination
  grind

/-- The first edge reads the third barycentric coordinate. -/
theorem orient_ab_combination (t : Triangle K) (α β γ : K)
    (h : α+β+γ=1) :
    orient t.a t.b (combination t α β γ) = γ*orient t.a t.b t.c := by
  unfold orient combination
  grind

/-- The second edge reads the first barycentric coordinate. -/
theorem orient_bc_combination (t : Triangle K) (α β γ : K)
    (h : α+β+γ=1) :
    orient t.b t.c (combination t α β γ) = α*orient t.a t.b t.c := by
  unfold orient combination
  grind

/-- The third edge reads the second barycentric coordinate. -/
theorem orient_ca_combination (t : Triangle K) (α β γ : K)
    (h : α+β+γ=1) :
    orient t.c t.a (combination t α β γ) = β*orient t.a t.b t.c := by
  unfold orient combination
  grind

/-- The three signed subtriangle areas sum to the full signed area. -/
theorem orientation_sum (t : Triangle K) (p : Point K) :
    orient t.b t.c p + orient t.c t.a p + orient t.a t.b p = orient t.a t.b t.c := by
  unfold orient
  grind

/-- Cramer's rule reconstructs any point from its signed subtriangle areas. -/
theorem barycentric_reconstruction (t : Triangle K) (p : Point K)
    (h : orient t.a t.b t.c ≠ 0) :
    p = combination t (orient t.b t.c p / orient t.a t.b t.c)
      (orient t.c t.a p / orient t.a t.b t.c)
      (orient t.a t.b p / orient t.a t.b t.c) := by
  apply Prod.ext
  · unfold combination orient at *
    grind
  · unfold combination orient at *
    grind

/-- The signed area ratios are affine coefficients. -/
theorem barycentric_sum (t : Triangle K) (p : Point K)
    (h : orient t.a t.b t.c ≠ 0) :
    orient t.b t.c p / orient t.a t.b t.c +
      orient t.c t.a p / orient t.a t.b t.c +
      orient t.a t.b p / orient t.a t.b t.c = 1 := by
  have hs := orientation_sum t p
  grind

/-- Positive barycentric semantics equals the three strict edge tests. -/
theorem interior_iff_strictEdges (t : Triangle K) (p : Point K)
    (ht : Counterclockwise t) : Interior t p ↔ StrictEdges t p := by
  change 0 < orient t.a t.b t.c at ht
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩
    unfold StrictEdges
    rw [orient_ab_combination t α β γ hs, orient_bc_combination t α β γ hs,
      orient_ca_combination t α β γ hs]
    exact ⟨OrderedRing.mul_pos hγ ht, OrderedRing.mul_pos hα ht, OrderedRing.mul_pos hβ ht⟩
  · intro ⟨hab, hbc, hca⟩
    have hne : orient t.a t.b t.c ≠ 0 := by grind
    exact ⟨_, _, _, positive_division hbc ht, positive_division hca ht,
      positive_division hab ht, barycentric_sum t p hne, barycentric_reconstruction t p hne⟩

/-- Nonnegative barycentric semantics equals the three weak edge tests. -/
theorem closed_iff_weakEdges (t : Triangle K) (p : Point K)
    (ht : Counterclockwise t) : Closed t p ↔ WeakEdges t p := by
  change 0 < orient t.a t.b t.c at ht
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩
    unfold WeakEdges
    rw [orient_ab_combination t α β γ hs, orient_bc_combination t α β γ hs,
      orient_ca_combination t α β γ hs]
    have ht' := Preorder.le_of_lt ht
    exact ⟨OrderedRing.mul_nonneg hγ ht', OrderedRing.mul_nonneg hα ht',
      OrderedRing.mul_nonneg hβ ht'⟩
  · intro ⟨hab, hbc, hca⟩
    have hne : orient t.a t.b t.c ≠ 0 := by grind
    exact ⟨_, _, _, nonnegative_division hbc ht, nonnegative_division hca ht,
      nonnegative_division hab ht, barycentric_sum t p hne, barycentric_reconstruction t p hne⟩

/-- All three corners of `t` are in the weak exterior half-plane of `u,v`. -/
def ExteriorCorners (u v : Point K) (t : Triangle K) : Prop :=
  orient u v t.a ≤ 0 ∧ orient u v t.b ≤ 0 ∧ orient u v t.c ≤ 0

/-- A finite union of six separating-edge candidates, using eighteen weak atoms. -/
def EdgeSeparated (s t : Triangle K) : Prop :=
  ExteriorCorners s.a s.b t ∨ ExteriorCorners s.b s.c t ∨ ExteriorCorners s.c s.a t ∨
  ExteriorCorners t.a t.b s ∨ ExteriorCorners t.b t.c s ∨ ExteriorCorners t.c t.a s

/-- Semantic interior disjointness: no point has positive barycentric coordinates in both. -/
def InteriorsDisjoint (s t : Triangle K) : Prop :=
  ∀ p : Point K, ¬ (Interior s p ∧ Interior t p)

/-- A weak half-plane containing all corners contains the entire closed triangle. -/
theorem closed_in_exterior (u v : Point K) (t : Triangle K) (p : Point K)
    (hcorners : ExteriorCorners u v t) (hp : Closed t p) : orient u v p ≤ 0 := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := hp
  obtain ⟨ha, hb, hc⟩ := hcorners
  rw [orient_combination u v t α β γ hs]
  have h1 := OrderedRing.mul_nonpos_of_nonneg_of_nonpos hα ha
  have h2 := OrderedRing.mul_nonpos_of_nonneg_of_nonpos hβ hb
  have h3 := OrderedRing.mul_nonpos_of_nonneg_of_nonpos hγ hc
  grind

/-- Every open-triangle point belongs to its closed triangle. -/
theorem interior_closed (t : Triangle K) (p : Point K) (hp : Interior t p) : Closed t p := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hs, he⟩ := hp
  exact ⟨α, β, γ, Preorder.le_of_lt hα, Preorder.le_of_lt hβ, Preorder.le_of_lt hγ, hs, he⟩

/-- Each of the eighteen-atom separator's six candidates excludes semantic
interior intersection. Weak inequalities allow boundary contact. -/
theorem edgeSeparated_implies_interiorsDisjoint (s t : Triangle K)
    (hs : Counterclockwise s) (ht : Counterclockwise t)
    (hsep : EdgeSeparated s t) : InteriorsDisjoint s t := by
  intro p ⟨hsp, htp⟩
  obtain ⟨hsab, hsbc, hsca⟩ := (interior_iff_strictEdges s p hs).mp hsp
  obtain ⟨htab, htbc, htca⟩ := (interior_iff_strictEdges t p ht).mp htp
  have hsc := interior_closed s p hsp
  have htc := interior_closed t p htp
  rcases hsep with h | h | h | h | h | h
  · have := closed_in_exterior _ _ _ _ h htc
    grind
  · have := closed_in_exterior _ _ _ _ h htc
    grind
  · have := closed_in_exterior _ _ _ _ h htc
    grind
  · have := closed_in_exterior _ _ _ _ h hsc
    grind
  · have := closed_in_exterior _ _ _ _ h hsc
    grind
  · have := closed_in_exterior _ _ _ _ h hsc
    grind

end ConvexUnfolding.TriangleSemantics
