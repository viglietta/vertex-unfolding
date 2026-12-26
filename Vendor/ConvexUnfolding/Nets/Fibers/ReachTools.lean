module

public import ConvexUnfolding.Development.ConnectedDevelopment

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Generic finite reachability lemmas

Small closure lemmas for the inherited inductive
`ConvexUnfolding.ConnectedDevelopment.Reach` (finite paths along a relation on
`Nat`): transitivity, symmetry for symmetric relations, isolated targets,
images under a vertex map, and the "first exit" lemma for a relation enlarged by
edges that start in a marked set. Nothing about any particular graph is asserted
here; these lemmas are used by the source-patch and gluing modules.
-/

@[expose] public section

namespace ConvexUnfolding.SectionG.ReachTools

open ConvexUnfolding.ConnectedDevelopment

/-- Unordered incidence of a pair of labels. -/
def Joins (p : Nat × Nat) (u v : Nat) : Prop := (p.1=u ∧ p.2=v) ∨ (p.1=v ∧ p.2=u)

theorem joins_symm {p : Nat × Nat} {u v : Nat} (h : Joins p u v) : Joins p v u := by
  unfold Joins at *; omega

theorem reach_trans {R : Nat → Nat → Prop} {a b c : Nat}
    (h1 : Reach R a b) (h2 : Reach R b c) : Reach R a c := by
  induction h2 with
  | refl => exact h1
  | step _ he ih => exact .step ih he

theorem reach_single {R : Nat → Nat → Prop} {a b : Nat} (h : R a b) : Reach R a b :=
  .step .refl h

/-- Reversal of paths for a symmetric relation. -/
theorem reach_symm {R : Nat → Nat → Prop} (hs : ∀u v, R u v → R v u) {a b : Nat}
    (h : Reach R a b) : Reach R b a := by
  induction h with
  | refl => exact .refl
  | step _ he ih => exact reach_trans (reach_single (hs _ _ he)) ih

theorem reach_mono {R T : Nat → Nat → Prop} (h : ∀u v, R u v → T u v) {a b : Nat}
    (hr : Reach R a b) : Reach T a b := reach_map R T h a b hr

/-- A vertex with no incoming edge is reached only from itself. -/
theorem reach_isolated {R : Nat → Nat → Prop} {z : Nat} (hz : ∀u, ¬R u z) {f : Nat}
    (h : Reach R f z) : f=z := by
  cases h with
  | refl => rfl
  | step _ he => exact absurd he (hz _)

/-- Image of a path under a vertex map; edges may collapse to loops. -/
theorem reach_image {R T : Nat → Nat → Prop} (p : Nat → Nat)
    (hp : ∀u v, R u v → T (p u) (p v) ∨ p u=p v) {a b : Nat}
    (h : Reach R a b) : Reach T (p a) (p b) := by
  induction h with
  | refl => exact .refl
  | @step i j _ he ih =>
    rcases hp i j he with ht|he'
    · exact .step ih ht
    · rw [←he']; exact ih

/-- First exit: if every edge of `R` is a `B` edge or starts in `P`, a path
either stays in `B` or reaches a point of `P` inside `B`. -/
theorem reach_first_exit {R B : Nat → Nat → Prop} {P : Nat → Prop}
    (h : ∀u v, R u v → B u v ∨ P u) {s g : Nat} (hr : Reach R s g) :
    Reach B s g ∨ ∃t, P t ∧ Reach B s t := by
  induction hr with
  | refl => exact Or.inl .refl
  | @step i j _ he ih =>
    rcases ih with hb|ht
    · rcases h i j he with hb'|hp
      · exact Or.inl (.step hb hb')
      · exact Or.inr ⟨i,hp,hb⟩
    · exact Or.inr ht

/-- A label-preserving relation preserves the label along paths. -/
theorem reach_label {R : Nat → Nat → Prop} (lab : Nat → Nat)
    (h : ∀u v, R u v → lab u=lab v) {a b : Nat} (hr : Reach R a b) : lab a=lab b := by
  induction hr with
  | refl => rfl
  | step _ he ih => exact ih.trans (h _ _ he)

end ConvexUnfolding.SectionG.ReachTools
