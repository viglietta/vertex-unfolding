module

public import ConvexUnfolding.Formula.CountingBalance

/-!
# A unique forced extension, including the empty formula

Copyright (c) 2026 Robert D. Barish. Apache-2.0.
-/

@[expose] public section

namespace ConvexUnfolding.CountingSource

open Complexity.SAT ConvexUnfolding.SATEncoding ConvexUnfolding.SATWeights

def forceVariable (n : Nat) (f : CNF) : CNF := f++[[⟨n,true⟩]]

def extendForced (n : Nat) (a : Assignment) : Assignment :=
  fun i => if i=n then true else a i

theorem forceVariable_nonempty (n : Nat) (f : CNF) : forceVariable n f≠[] := by
  simp [forceVariable]

theorem forceVariable_three (n : Nat) (f : CNF) (hf : IsThreeCNF f) :
    IsThreeCNF (forceVariable n f) := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact hf c h
  · have he : c=[⟨n,true⟩] := by simpa using h
    simp [he]

theorem forceVariable_covers (n : Nat) (f : CNF) (hc : Covers (List.range n) f) :
    Covers (List.range (n+1)) (forceVariable n f) := by
  intro c hcf l hl
  rcases List.mem_append.mp hcf with h | h
  · have hi := List.mem_range.mp (hc c h l hl)
    apply List.mem_range.mpr
    omega
  · have he : c=[⟨n,true⟩] := by simpa using h
    have he' : l=⟨n,true⟩ := by simpa [he] using hl
    simp [he']

theorem eval_forceVariable (n : Nat) (f : CNF) (a : Assignment) :
    evalCNF a (forceVariable n f)=(evalCNF a f && a n) := by
  simp [forceVariable,evalCNF_append,evalCNF_cons,evalClause_cons]

theorem forced_extension_bijection (n : Nat) (f : CNF) (hc : Covers (List.range n) f) :
    Nonempty (SolutionBijection (FiniteSatSolution n f)
      (FiniteSatSolution (n+1) (forceVariable n f))) := by
  let forward : FiniteSatSolution n f → FiniteSatSolution (n+1) (forceVariable n f) := fun a =>
    ⟨extendForced n a.val,by
      constructor
      · intro i hi
        have hn : i≠n := by omega
        simp [extendForced,hn,a.property.1 i (by omega)]
      · have he : evalCNF (extendForced n a.val) f=evalCNF a.val f := by
          apply evalCNF_congr_on_variables (List.range n) f hc
          intro i hi
          have hn : i≠n := Nat.ne_of_lt (List.mem_range.mp hi)
          simp [extendForced,hn]
        simp [eval_forceVariable,he,a.property.2,extendForced]⟩
  let backward : FiniteSatSolution (n+1) (forceVariable n f) → FiniteSatSolution n f := fun b =>
    ⟨truncateAssignment n b.val,by
      constructor
      · intro i hi
        simp [truncateAssignment,Nat.not_lt.mpr hi]
      · have he : evalCNF (truncateAssignment n b.val) f=evalCNF b.val f := by
          apply evalCNF_congr_on_variables (List.range n) f hc
          intro i hi
          simp [truncateAssignment,List.mem_range.mp hi]
        rw [he]
        exact (Bool.and_eq_true_iff.mp ((eval_forceVariable n f b.val).symm.trans b.property.2)).1⟩
  refine ⟨⟨forward,backward,?_,?_⟩⟩
  · intro a
    apply Subtype.ext
    funext i
    by_cases hi : i<n
    · have hn : i≠n := Nat.ne_of_lt hi
      simp [forward,backward,truncateAssignment,extendForced,hi,hn]
    · have hn : n≤i := by omega
      simp [backward,truncateAssignment,hi,a.property.1 i hn]
  · intro b
    apply Subtype.ext
    funext i
    have hn : b.val n=true :=
      (Bool.and_eq_true_iff.mp ((eval_forceVariable n f b.val).symm.trans b.property.2)).2
    by_cases he : i=n
    · simp [forward,extendForced,he,hn]
    · by_cases hi : i<n
      · simp [forward,backward,extendForced,truncateAssignment,he,hi]
      · have hge : n+1≤i := by omega
        simp [forward,backward,extendForced,truncateAssignment,he,hi,b.property.1 i hge]

/-- Every finite 3-CNF, including the true empty formula and formulas with
unused declared variables, has a bijective positive balanced weight encoding. -/
theorem finite_three_sat_balanced_bijection_all_cases (n : Nat) (f : CNF)
    (hf : IsThreeCNF f) (hc : Covers (List.range n) f) :
    Nonempty (SolutionBijection (FiniteSatSolution n f)
      (IndexedSubsetSolution (correctedWeights (List.range (n+1)) (forceVariable n f))
        (target (List.range (n+1)) (forceVariable n f)))) := by
  obtain ⟨ab⟩ := forced_extension_bijection n f hc
  obtain ⟨bc⟩ := finite_sat_balanced_bijection (n+1) (forceVariable n f)
    (forceVariable_three n f hf) (forceVariable_covers n f hc) (forceVariable_nonempty n f)
  exact ⟨ab.comp bc⟩

end ConvexUnfolding.CountingSource
