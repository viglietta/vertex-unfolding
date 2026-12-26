module

public import ConvexUnfolding.Machines.Verifier.HullScanTools
public import ConvexUnfolding.Input.BinaryHullSupport

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# A checkable characterization of `hullFacets vs = some L`

Pure statements about the unchanged definitions in
`BinaryTarget` (`BinaryTargetValidation`). No program occurs here.

`hullFacets_eq_some_iff` proves that `hullFacets vs = some L` holds exactly
when

* `4 ≤ vs.length` and `vs.Nodup`, and `fullDimension vs`;
* `L` is strictly increasing in the lexicographic order of label triples
  (the order of the original `candidates` enumeration);
* every `f ∈ L` has `f.a < f.b < f.c < vs.length`, is `supporting` and has
  `exactlyThreeZeros`;
* every vertex index occurs in some `f ∈ L` (`containsVertex`);
* every supporting candidate `⟨a,b,c⟩` with `a < b < c < vs.length` is in `L`.

This replaces the comparison of the filtered candidate list with `L` by
membership checks; it is an equivalence, so no accepted or rejected input
changes. `hullAccepts_eq` adds the redundant `checkAllSupports` conjunct of
`meshFromData`, using the inherited `BinaryHullSupport.hullFacets_all_supports`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionG.HullConditions

open ConvexUnfolding.RationalArea
open ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionG.HullScanTools

/-- Strict lexicographic order of label triples. -/
def lexLt (f g : FacetLabel) : Prop :=
  f.a<g.a ∨ (f.a=g.a ∧ (f.b<g.b ∨ (f.b=g.b ∧ f.c<g.c)))

theorem lexLt_irrefl (f : FacetLabel) : ¬lexLt f f := by
  unfold lexLt; omega

theorem lexLt_asymm (f g : FacetLabel) (h : lexLt f g) : ¬lexLt g f := by
  unfold lexLt at *; omega

theorem mem_candidates_inner (n a : Nat) (f : FacetLabel)
    (hf : f∈(List.range n).flatMap fun b =>
      ((List.range n).filter fun c => decide (a<b ∧ b<c)).map (fun c => (⟨a,b,c⟩ : FacetLabel))) :
    f.a=a := by
  simp only [List.mem_flatMap,List.mem_map] at hf
  obtain ⟨b,_,c,_,rfl⟩ := hf
  rfl

theorem candidates_pairwise (n : Nat) : (candidates n).Pairwise lexLt := by
  unfold candidates
  rw [List.pairwise_flatMap]
  constructor
  · intro a _
    rw [List.pairwise_flatMap]
    constructor
    · intro b _
      rw [List.pairwise_map]
      apply List.Pairwise.filter
      apply List.pairwise_lt_range.imp
      intro c₁ c₂ h
      exact Or.inr ⟨rfl,Or.inr ⟨rfl,h⟩⟩
    · apply List.pairwise_lt_range.imp
      intro b₁ b₂ h x hx y hy
      simp only [List.mem_map] at hx hy
      obtain ⟨c₁,_,rfl⟩ := hx
      obtain ⟨c₂,_,rfl⟩ := hy
      exact Or.inr ⟨rfl,Or.inl h⟩
  · apply List.pairwise_lt_range.imp
    intro a₁ a₂ h x hx y hy
    have hxa := mem_candidates_inner n a₁ x hx
    have hya := mem_candidates_inner n a₂ y hy
    left
    rw [hxa,hya]
    exact h

/-- The checkable conditions. -/
def HullConditions (vs : List Q3) (L : List FacetLabel) : Prop :=
  (4≤vs.length ∧ vs.Nodup) ∧ fullDimension vs=true ∧ L.Pairwise lexLt ∧
  (∀f, f∈L → f.a<f.b ∧ f.b<f.c ∧ f.c<vs.length ∧ supporting vs f=true ∧
    exactlyThreeZeros vs f=true) ∧
  (∀i, i<vs.length → ∃f, f∈L ∧ containsVertex f i=true) ∧
  (∀a b c, a<b → b<c → c<vs.length → supporting vs ⟨a,b,c⟩=true → (⟨a,b,c⟩ : FacetLabel)∈L)

theorem hullFacets_eq_some_iff (vs : List Q3) (L : List FacetLabel) :
    hullFacets vs=some L ↔ HullConditions vs L := by
  have hsorted := candidates_pairwise vs.length
  constructor
  · intro h
    unfold hullFacets at h
    split at h
    next hg =>
      dsimp at h
      split at h
      next hc =>
        cases Option.some.inj h
        simp only [Bool.and_eq_true,decide_eq_true_eq] at hg hc
        obtain ⟨hall,hcov⟩ := hc
        refine ⟨hg.1,hg.2,hsorted.filter _,?_,?_,?_⟩
        · intro f hf
          have hm := List.mem_filter.mp hf
          have hc := (mem_candidates vs.length f).mp hm.1
          exact ⟨hc.1,hc.2.1,hc.2.2,hm.2,List.all_eq_true.mp hall f hf⟩
        · intro i hi
          have := List.all_eq_true.mp hcov i (List.mem_range.mpr hi)
          exact List.any_eq_true.mp this
        · intro a b c hab hbc hcn hs
          apply List.mem_filter.mpr
          exact ⟨(mem_candidates vs.length _).mpr ⟨hab,hbc,hcn⟩,hs⟩
      next => simp at h
    next => simp at h
  · rintro ⟨hg,hfd,hsortL,hlab,hcov,hcomp⟩
    have hfs : (candidates vs.length).filter (supporting vs)=L := by
      apply eq_of_pairwise_mem lexLt lexLt_irrefl lexLt_asymm _ _ (hsorted.filter _) hsortL
      intro f
      rw [List.mem_filter,mem_candidates]
      constructor
      · rintro ⟨⟨hab,hbc,hcn⟩,hs⟩
        cases f
        exact hcomp _ _ _ hab hbc hcn hs
      · intro hf
        obtain ⟨hab,hbc,hcn,hs,_⟩ := hlab f hf
        exact ⟨⟨hab,hbc,hcn⟩,hs⟩
    unfold hullFacets
    have h1 : (decide (4≤vs.length ∧ vs.Nodup) && fullDimension vs)=true := by
      simp [hg,hfd]
    have h2 : (L.all (exactlyThreeZeros vs) &&
        (List.range vs.length).all (fun i => L.any (fun f => containsVertex f i)))=true := by
      simp only [Bool.and_eq_true,List.all_eq_true,List.any_eq_true,List.mem_range]
      exact ⟨fun f hf => (hlab f hf).2.2.2.2,hcov⟩
    simp only [h1,h2,↓reduceIte,hfs]

/-- The hull part of `meshFromData`, including the redundant support check. -/
def hullAccepts (vs : List Q3) (L : List FacetLabel) : Bool :=
  match hullFacets vs with
  | some fs => decide (fs=L ∧ checkAllSupports vs fs=true)
  | none => false

theorem hullAccepts_eq (vs : List Q3) (L : List FacetLabel) :
    hullAccepts vs L=decide (hullFacets vs=some L) := by
  unfold hullAccepts
  cases h : hullFacets vs with
  | none => simp
  | some fs =>
    have hs := hullFacets_all_supports vs fs h
    by_cases he : fs=L
    · subst he; simp [hs]
    · simp [he]

end ConvexUnfolding.SectionG.HullConditions
