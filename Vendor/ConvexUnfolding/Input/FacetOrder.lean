module

public import ConvexUnfolding.Input.BinaryTargetValidation
import Lean.Elab.Tactic.Omega

/-!
# Canonical order of finite facet labels

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0

The literal increasing-triple enumeration is strictly lexicographically
ordered. Filtering preserves that order, and a strictly ordered finite list
is uniquely determined by its members. No geometric or hull-scan assumption
is used by the ordering results.
-/

@[expose] public section
namespace ConvexUnfolding.FacetOrder

open BinaryTarget

/-- The ordinary strict lexicographic order on the three original indices. -/
def Lex (f g : FacetLabel) : Prop :=
  f.a<g.a ∨ (f.a=g.a ∧ f.b<g.b) ∨ (f.a=g.a ∧ f.b=g.b ∧ f.c<g.c)

theorem lex_irrefl (f : FacetLabel) : ¬Lex f f := by simp [Lex]

theorem lex_asymm (f g : FacetLabel) (h : Lex f g) : ¬Lex g f := by
  unfold Lex at *
  omega

theorem lex_trans (f g h : FacetLabel) (hfg : Lex f g) (hgh : Lex g h) : Lex f h := by
  unfold Lex at *
  omega

/-- The actual nested range/filtered-range enumeration has strict increasing
lexicographic order, before any supporting-plane filter is applied. -/
theorem candidates_pairwise (n : Nat) : (candidates n).Pairwise Lex := by
  unfold candidates
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a ha
    apply List.pairwise_flatMap.mpr
    constructor
    · intro b hb
      apply List.pairwise_map.mpr
      apply ((List.pairwise_lt_range (n:=n)).filter _).imp
      intro x y hxy
      exact Or.inr (Or.inr ⟨rfl,rfl,hxy⟩)
    · apply (List.pairwise_lt_range (n:=n)).imp
      intro b c hbc x hx y hy
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
      exact Or.inr (Or.inl ⟨rfl,hbc⟩)
  · apply (List.pairwise_lt_range (n:=n)).imp
    intro a b hab x hx y hy
    obtain ⟨c,hc,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨d,hd,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    exact Or.inl hab

theorem filtered_candidates_pairwise (n : Nat) (keep : FacetLabel → Bool) :
    ((candidates n).filter keep).Pairwise Lex :=
  (candidates_pairwise n).filter keep

/-- An asymmetric order and equal members suffice for uniqueness of finite
strictly ordered lists; no multiplicity or ordering premise is inferred. -/
theorem pairwise_eq_of_mem_iff {α : Type u} (R : α → α → Prop)
    (hasymm : ∀a b, R a b → ¬R b a) (xs ys : List α)
    (hx : xs.Pairwise R) (hy : ys.Pairwise R)
    (hm : ∀a, a∈xs ↔ a∈ys) : xs=ys := by
  classical
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hh := (hm y).mpr (by simp)
      simp at hh
  | cons x xs ih =>
    cases ys with
    | nil =>
      have hh := (hm x).mp (by simp)
      simp at hh
    | cons y ys =>
      have hx' := List.pairwise_cons.mp hx
      have hy' := List.pairwise_cons.mp hy
      have he : x=y := by
        apply Classical.byContradiction
        intro hne
        have hxy : x∈ys := by
          have hh := (hm x).mp (by simp)
          exact (List.mem_cons.mp hh).resolve_left hne
        have hyx : y∈xs := by
          have hh := (hm y).mpr (by simp)
          exact (List.mem_cons.mp hh).resolve_left (Ne.symm hne)
        exact hasymm x y (hx'.1 y hyx) (hy'.1 x hxy)
      subst y
      have hxx : x∉xs := by intro h; exact hasymm x x (hx'.1 x h) (hx'.1 x h)
      have hxy : x∉ys := by intro h; exact hasymm x x (hy'.1 x h) (hy'.1 x h)
      have htail : ∀a, a∈xs ↔ a∈ys := by
        intro a
        by_cases he : a=x
        · subst a
          simp only [hxx,hxy]
        · simpa only [List.mem_cons,he,false_or] using hm a
      exact congrArg (List.cons x) (ih ys hx'.2 hy'.2 htail)

/-- A canonical facet list is uniquely determined by its geometric members. -/
theorem lex_list_eq_of_mem_iff (fs gs : List FacetLabel)
    (hf : fs.Pairwise Lex) (hg : gs.Pairwise Lex)
    (hm : ∀f, f∈fs ↔ f∈gs) : fs=gs :=
  pairwise_eq_of_mem_iff Lex lex_asymm fs gs hf hg hm

theorem eq_filtered_candidates (fs : List FacetLabel) (n : Nat)
    (keep : FacetLabel → Bool) (horder : fs.Pairwise Lex)
    (hm : ∀f, f∈fs ↔ f∈candidates n ∧ keep f=true) :
    fs=(candidates n).filter keep := by
  apply lex_list_eq_of_mem_iff fs _ horder (filtered_candidates_pairwise n keep)
  intro f
  simpa only [List.mem_filter] using hm f

end ConvexUnfolding.FacetOrder
