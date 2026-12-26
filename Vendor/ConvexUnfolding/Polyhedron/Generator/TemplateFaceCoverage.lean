module

public import ConvexUnfolding.Polyhedron.Generator.GuardPlanData

/-! Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
Both oriented stellar replays end in exactly the triangles of the unchanged
guard template, up to corner permutation and list order. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.TemplateFaceCoverage
open HistoryPlan FixedGuardData

def corners (f : Labels) : List Nat := [f.1,f.2.1,f.2.2]
def covers (xs ys : List Labels) : Bool :=
  xs.all fun f => ys.any fun g => decide ((corners f).Perm (corners g))

theorem covers_sound (xs ys : List Labels) (h : covers xs ys=true) :
    ∀ f, f∈xs → ∃ g, g∈ys ∧ (corners f).Perm (corners g) := by
  intro f hf
  have hh := List.all_eq_true.mp h f hf
  obtain ⟨g,hg,hfg⟩ := List.any_eq_true.mp hh
  exact ⟨g,hg,of_decide_eq_true hfg⟩

set_option maxRecDepth 20000

theorem positive_covers_template : covers positiveFinal templateFaces=true := by decide +kernel
theorem template_covers_positive : covers templateFaces positiveFinal=true := by decide +kernel
theorem negative_covers_template : covers negativeFinal templateFaces=true := by decide +kernel
theorem template_covers_negative : covers templateFaces negativeFinal=true := by decide +kernel

theorem positive_final_exact :
    (∀ f, f∈positiveFinal → ∃ g, g∈templateFaces ∧ (corners f).Perm (corners g)) ∧
    (∀ g, g∈templateFaces → ∃ f, f∈positiveFinal ∧ (corners g).Perm (corners f)) :=
  ⟨covers_sound _ _ positive_covers_template,covers_sound _ _ template_covers_positive⟩

theorem negative_final_exact :
    (∀ f, f∈negativeFinal → ∃ g, g∈templateFaces ∧ (corners f).Perm (corners g)) ∧
    (∀ g, g∈templateFaces → ∃ f, f∈negativeFinal ∧ (corners g).Perm (corners f)) :=
  ⟨covers_sound _ _ negative_covers_template,covers_sound _ _ template_covers_negative⟩

end ConvexUnfolding.SectionC.TemplateFaceCoverage
