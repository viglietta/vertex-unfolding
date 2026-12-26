module

public import ConvexUnfolding.Machines.RegisteredSharpP

/-!
Copyright (c) 2026 Robert D. Barish.
Apache-2.0. Positivity connects the actual registered counting class to the
actual registered NP class. No alternative machine or runtime predicate is used.
-/

@[expose] public section
namespace ConvexUnfolding.MachineCounting
open Complexity ConvexUnfolding.CountingBridge

theorem countBounded_pos_iff (n : Nat) (check : Word → Bool) :
    0 < countBounded n check ↔ ∃ w : Word, w.length ≤ n ∧ check w = true := by
  rw [countBounded_eq_filter]
  constructor
  · intro hp
    cases h : (boundedWords n).filter check with
    | nil => simp [h] at hp
    | cons w ws =>
      have hm : w ∈ (boundedWords n).filter check := by rw [h]; simp
      have hh := List.mem_filter.mp hm
      exact ⟨w,(boundedWords_mem n w).mp hh.1,hh.2⟩
  · rintro ⟨w,hw,hc⟩
    have hm : w ∈ (boundedWords n).filter check :=
      List.mem_filter.mpr ⟨(boundedWords_mem n w).mpr hw,hc⟩
    cases h : (boundedWords n).filter check with
    | nil => simp [h] at hm
    | cons a as => simp

theorem sharpP_positive_inNP {f : Word → Nat} (hf : InSharpP f) :
    InNP (fun x => 0 < f x) := by
  obtain ⟨V,c,k,check,hV,hcheck,hcount⟩ := inVerifierSharpP_of_inSharpP hf
  refine ⟨V,c,k,hV,?_⟩
  intro x
  change 0 < f x ↔ _
  rw [hcount x,countBounded_pos_iff]
  simp only [← hcheck]

/-- Every actual NP language is the positive support of an actual #P
function, using its polynomial-time verifier and the proved unique guesser.
The local classical Boolean predicate only states acceptance semantics;
the constructed machine is the actual verifier/guesser from RegisteredSharpP. -/
theorem inNP_exists_sharpP_support {L : Language} (hL : InNP L) :
    ∃ f : Word → Nat, InSharpP f ∧ ∀ x, L x ↔ 0 < f x := by
  classical
  obtain ⟨V,c,k,hV,haccept⟩ := hL
  let check : Word → Word → Bool := fun x w => decide (Accepts V (pairWords x w))
  let f : Word → Nat := fun x => countBounded (powerBound c k x.length) (check x)
  have hf : InSharpP f := by
    apply inSharpP_of_inVerifierSharpP
    exact ⟨V,c,k,check,hV,by intro x w; simp [check],fun _ => rfl⟩
  refine ⟨f,hf,?_⟩
  intro x
  change L x ↔ 0 < countBounded (powerBound c k x.length) (check x)
  rw [countBounded_pos_iff]
  simpa [check] using haccept x

theorem sharpPHard_positive_npHard {g : Word → Nat} (hg : SharpPHard g) :
    NPHard (fun x => 0 < g x) := by
  intro L hL
  obtain ⟨f,hf,hsupport⟩ := inNP_exists_sharpP_support hL
  obtain ⟨r,hr,hcount⟩ := hg f hf
  refine ⟨r,hr,?_⟩
  intro x
  simpa only [hcount x] using hsupport x

theorem sharpPComplete_positive_npComplete {g : Word → Nat}
    (hg : SharpPComplete g) : NPComplete (fun x => 0 < g x) :=
  ⟨sharpP_positive_inNP hg.1,sharpPHard_positive_npHard hg.2⟩

end ConvexUnfolding.MachineCounting
