module

public import ConvexUnfolding.Polyhedron.PointwiseStellarBirth

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Backward partial-evaluation safety and forward pointwise geometry for the actual
finite emitted-normal and vertex history. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.PointwiseStellarHistory
open ConvexUnfolding.SectionC.ExprSafety
open ConvexUnfolding.SectionC.LiteralStellarBirth
open ConvexUnfolding.SectionC.LiteralStellarHistory
open ConvexUnfolding.SectionC.PointwiseEvaluation
open ConvexUnfolding.SectionC.PointwiseStellarValues
open ConvexUnfolding.SectionC.PointwiseStellarBirth
open ConvexUnfolding.SectionC.StellarHistoryJet (Birth Step)

theorem split_defined_parent (u : Rat) (f : EFacet) (b : Birth)
    (hg : ∀ g, g∈split f b → g.DefinedAt u) : f.DefinedAt u := by
  have h := hg ⟨f.p1,f.p2,birthPoint f b,(side0 f b).normal⟩ (by simp [split])
  exact birthPoint_defined_parent u f b h.2.2.1

theorem step_defined_parent (u : Rat) (fs : List EFacet) (s : Step) (out : List EFacet)
    (ho : step fs s=some out) (hout : ∀ f, f∈out → f.DefinedAt u) :
    ∀ f, f∈fs → f.DefinedAt u := by
  unfold step at ho
  obtain ⟨f,hfget,he⟩ := Option.bind_eq_some_iff.mp ho
  cases Option.some.inj he
  have hsplit : ∀ g, g∈split f s.birth → g.DefinedAt u := by
    intro g hg
    exact hout g (by simp [hg])
  have hparent := split_defined_parent u f s.birth hsplit
  obtain ⟨hi,hif⟩ := List.getElem?_eq_some_iff.mp hfget
  have heq : fs.take s.facetIndex ++ f::fs.drop (s.facetIndex+1)=fs := by
    rw [← hif,List.getElem_cons_drop hi,List.take_append_drop]
  intro g hg
  rw [← heq] at hg
  simp only [List.mem_append,List.mem_cons] at hg
  rcases hg with hleft | hsame | hright
  · exact hout g (by simp [hleft])
  · cases hsame; exact hparent
  · exact hout g (by simp [hright])

/-- Successful final output evaluation checks all earlier removed facets as
well: strict AST dependencies retain every parent input inside the child apex. -/
theorem history_defined_parent (u : Rat) (fs : List EFacet) (ss : List Step) (out : List EFacet)
    (ho : history fs ss=some out) (hout : ∀ f, f∈out → f.DefinedAt u) :
    ∀ f, f∈fs → f.DefinedAt u := by
  induction ss generalizing fs with
  | nil => cases Option.some.inj ho; exact hout
  | cons s ss ih =>
    unfold history at ho
    obtain ⟨mid,hm,ho⟩ := Option.bind_eq_some_iff.mp ho
    exact step_defined_parent u fs s mid hm (ih mid ho)

theorem step_pointwise (squeeze : Rat) (fs : List EFacet) (st : Step) (out : List EFacet)
    (hf : ∀ f, f∈fs → PointwiseStellarAlgebra.Good squeeze (f.value (squeeze*squeeze)))
    (ho : step fs st=some out) (hout : ∀ f, f∈out → f.DefinedAt (squeeze*squeeze)) :
    ∀ f, f∈out → PointwiseStellarAlgebra.Good squeeze (f.value (squeeze*squeeze)) := by
  unfold step at ho
  obtain ⟨f,hfget,he⟩ := Option.bind_eq_some_iff.mp ho
  cases Option.some.inj he
  have hchild := hout ⟨f.p1,f.p2,birthPoint f st.birth,(side0 f st.birth).normal⟩ (by simp [split])
  have hparent := hf f (List.mem_of_getElem? hfget)
  have hnew := split_pointwise squeeze f st.birth hparent hchild.2.2.1
  intro g hg
  simp only [List.mem_append] at hg
  rcases hg with (hleft | hmid) | hright
  · exact hf g (List.mem_of_mem_take hleft)
  · exact hnew g hmid
  · exact hf g (List.mem_of_mem_drop hright)

/-- Literal ordinary-value geometry for the whole history, with no supplied
intermediate-node correctness or regularity certificates. -/
theorem history_pointwise (s : Rat) (fs : List EFacet) (ss : List Step) (out : List EFacet)
    (hf : ∀ f, f∈fs → PointwiseStellarAlgebra.Good s (f.value (s*s)))
    (ho : history fs ss=some out) (hout : ∀ f, f∈out → f.DefinedAt (s*s)) :
    ∀ f, f∈out → PointwiseStellarAlgebra.Good s (f.value (s*s)) := by
  induction ss generalizing fs with
  | nil => cases Option.some.inj ho; exact hf
  | cons st ss ih =>
    unfold history at ho
    obtain ⟨mid,hm,ho⟩ := Option.bind_eq_some_iff.mp ho
    have hmid := history_defined_parent (s*s) mid ss out ho hout
    exact ih mid (step_pointwise s fs st mid hf hm hmid) ho

end ConvexUnfolding.SectionC.PointwiseStellarHistory
