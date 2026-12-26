module

public import ConvexUnfolding.Polyhedron.LiteralBodyCertificate

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
An independent finite index check guarantees literal history execution. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.StellarHistoryTotal
open ConvexUnfolding.SectionC.LiteralStellarBirth
open ConvexUnfolding.SectionC.LiteralStellarHistory
open ConvexUnfolding.SectionC.StellarHistoryJet (Step)

/-- Each successful birth replaces one current facet by exactly three facets. -/
def indicesAccepted : Nat → List Step → Bool
  | _,[] => true
  | n,s::ss => decide (s.facetIndex<n) && indicesAccepted (n+2) ss

theorem step_exists (fs : List EFacet) (s : Step) (hi : s.facetIndex<fs.length) :
    ∃ out, step fs s=some out ∧ out.length=fs.length+2 := by
  let f := fs[s.facetIndex]
  have hget : fs[s.facetIndex]?=some f := List.getElem?_eq_getElem hi
  let out := fs.take s.facetIndex++split f s.birth++fs.drop (s.facetIndex+1)
  refine ⟨out,?_,?_⟩
  · simp [step,hget,out]
  · simp only [out,List.length_append,List.length_take,List.length_drop,split,
      List.length_cons,List.length_nil]
    omega

/-- No geometric assumption is needed to prove that all current facet indices exist. -/
theorem history_exists (fs : List EFacet) (ss : List Step)
    (hi : indicesAccepted fs.length ss=true) :
    ∃ out, history fs ss=some out ∧ out.length=fs.length+2*ss.length := by
  induction ss generalizing fs with
  | nil => exact ⟨fs,rfl,by simp⟩
  | cons s ss ih =>
    simp only [indicesAccepted,Bool.and_eq_true,decide_eq_true_eq] at hi
    obtain ⟨mid,hm,hlen⟩ := step_exists fs s hi.1
    have hit : indicesAccepted mid.length ss=true := by rw [hlen]; exact hi.2
    obtain ⟨out,ho,holen⟩ := ih mid hit
    refine ⟨out,by simp [history,hm,ho],?_⟩
    simp only [List.length_cons]
    omega

end ConvexUnfolding.SectionC.StellarHistoryTotal
