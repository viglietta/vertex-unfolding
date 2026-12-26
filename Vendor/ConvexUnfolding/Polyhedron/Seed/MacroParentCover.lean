module

public import ConvexUnfolding.Polyhedron.Seed.MacroDependencySafety

/-!
# Small checked parent certificates for dependency coverage

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0

Each non-root register names one strictly later register that actually uses it.
The finite checker establishes full backward coverage by decreasing distance
from the end of the program. No computed transitive-closure list is trusted.
-/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroDependencyLayout

open CircuitProgram MacroCircuitLift PointwiseEvaluation

def parentCover (graph : List (List Nat)) (roots parents : List Nat) : Bool :=
  (List.range graph.length).all fun i =>
    decide (i∈roots) ||
      match parents[i]? with
      | none => false
      | some j => decide (i<j ∧ j<graph.length) &&
          match graph[j]? with
          | none => false
          | some deps => decide (i∈deps)

/-- A checked forward parent forest propagates any backward-closed property
from the declared roots to every graph index. -/
theorem parentCover_sound (graph : List (List Nat)) (roots parents : List Nat)
    (hc : parentCover graph roots parents=true) (P : Nat → Prop)
    (hroots : ∀i, i∈roots → P i)
    (hdeps : ∀j deps, graph[j]?=some deps → P j → ∀i, i∈deps → P i) :
    ∀i, i<graph.length → P i := by
  have hmain : ∀k : Nat, ∀i : Nat, i<graph.length → graph.length-i≤k → P i := by
    intro k
    induction k with
    | zero => intro i hi hmeasure; omega
    | succ k ih =>
      intro i hi hmeasure
      have hrow := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
      change (decide (i∈roots) ||
        match parents[i]? with
        | none => false
        | some j => decide (i<j ∧ j<graph.length) &&
            match graph[j]? with
            | none => false
            | some deps => decide (i∈deps))=true at hrow
      rw [Bool.or_eq_true] at hrow
      rcases hrow with hroot | hparent
      · exact hroots i (of_decide_eq_true hroot)
      · cases hp : parents[i]? with
        | none => simp [hp] at hparent
        | some j =>
          cases hd : graph[j]? with
          | none => simp [hp,hd] at hparent
          | some deps =>
            have hvalid : (i<j ∧ j<graph.length) ∧ i∈deps := by
              simpa only [hp,hd,Bool.and_eq_true,decide_eq_true_eq] using hparent
            have hless : graph.length-j≤k := by omega
            have hj : P j := ih j hvalid.1.2 hless
            exact hdeps j deps hd hj i hvalid.2
  intro i hi
  exact hmain (graph.length-i) i hi (Nat.le_refl _)

/-- The dependency graph is a projection of the actual instruction list.
Its checked parent certificate therefore proves ordinary expression safety
for every register of a successful literal execution. -/
theorem run_parentCover_sound (u : Rat) (p : List Instruction) (env : List Node)
    (hr : run [] p=some env) (graph : List (List Nat)) (roots parents : List Nat)
    (hg : graph=p.map inputs) (hc : parentCover graph roots parents=true)
    (hd : KnownDefined u env roots) :
    ∀i, i<p.length → DefinedAt u (expressionAt env i) := by
  have hall := parentCover_sound graph roots parents hc
    (fun i => DefinedAt u (expressionAt env i)) hd (by
      intro j deps hj hdefined i hi
      rw [hg,List.getElem?_map] at hj
      cases hins : p[j]? with
      | none => simp [hins] at hj
      | some ins =>
        have he : inputs ins=deps := by simpa only [hins,Option.map_some,Option.some.injEq] using hj
        apply run_input_defined u p env hr j ins hins hdefined i
        rw [he]
        exact hi)
  intro i hi
  apply hall i
  simpa only [hg,List.length_map] using hi

end ConvexUnfolding.SectionC.MacroDependencyLayout
