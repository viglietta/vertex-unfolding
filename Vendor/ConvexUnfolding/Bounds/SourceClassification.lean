module

public import ConvexUnfolding.Machines.Verifier.CountingEndpoint
public import ConvexUnfolding.Formula.CNSDecision

/-! Copyright (c) 2026 Robert D. Barish.
Apache-2.0. Completeness of the literal total binary CNF source language.
Its syntax and finite assignment semantics are independent of parser success.
No geometric target classification is asserted. -/

@[expose] public section
namespace ConvexUnfolding.BinarySource
open Complexity ConvexUnfolding.MachineCounting

def language (bits : Word) : Prop :=
  ∃ s : Source, CNSSyntax s bits ∧
    ∃ w : Word, w.length=s.variables ∧ satWordCheck s.clauses w=true

theorem language_iff_positive (bits : Word) : language bits ↔ 0<count bits := by
  rw [count_positive_iff]
  constructor
  · rintro ⟨s,hs,w,hw,hc⟩
    exact ⟨s,(parse_iff_syntax bits s).mpr hs,w,hw,hc⟩
  · rintro ⟨s,hs,w,hw,hc⟩
    exact ⟨s,(parse_iff_syntax bits s).mp hs,w,hw,hc⟩

theorem cns_positive_npComplete : NPComplete (fun bits => 0<count bits) :=
  sharpPComplete_positive_npComplete CNSVerifier.Full.cns_sharpPComplete

/-- Registered NP-completeness for the actual independently specified CNS
grammar and declared finite assignment semantics. -/
theorem cns_npComplete : NPComplete language := by
  refine ⟨inNP_congr (fun bits => (language_iff_positive bits).symm)
    cns_positive_npComplete.1,?_⟩
  intro L hL
  obtain ⟨r,hr,hcorrect⟩ := cns_positive_npComplete.2 L hL
  exact ⟨r,hr,fun x => (hcorrect x).trans (language_iff_positive (r x)).symm⟩

end ConvexUnfolding.BinarySource
