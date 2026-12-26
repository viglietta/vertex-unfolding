module

public import ConvexUnfolding.Nets.Fibers.SourcePatchCuts
public import ConvexUnfolding.Polyhedron.Source.SourceRows

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The source-patch model is the constructor's source patch

Ties the face and label numbering of `ConvexUnfolding.Nets.Fibers.SourcePatchDual` /
`ConvexUnfolding.Nets.Fibers.SourcePatchCuts` to the inherited emission
`SourceRows.labels 2 285 N` (sources `A_j = 285+j`), for every `N`:

* `faceLabels_actual`: model faces `0..2N` are, in order, the emitted source faces;
* `label_incidence`: for every label `3i+k`, its two actual endpoints are corners
  of exactly the two (distinct) model faces `patchEnds N i k` and of no other
  source face; so the model's dual incidences are the actual ones.

Supporting finite checks (`decide +kernel`, not used for uniformity):
`tree_count_three` (41 trees for `N = 3`) and `tree_count_four` (153 for `N = 4`).

-/

@[expose] public section

namespace ConvexUnfolding.SectionG.SourcePatchLabels

open ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.SourcePatchCuts

/-- Face `f` of a patch whose first rung starts at vertex `p` and whose sources
are `q, q+1, ...`, with `n` sources. -/
def gen (p q n f : Nat) : Nat × Nat × Nat :=
  if f=2*n then (0,1,if n=0 then p else q+n-1)
  else if f%2=0 then (if f/2=0 then p else q+f/2-1,0,q+f/2)
  else (1,if f/2=0 then p else q+f/2-1,q+f/2)

theorem labels_gen (p q n : Nat) :
    SectionD.SourceRows.labels p q n=List.ofFn (fun f : Fin (2*n+1) => gen p q n f.val) := by
  induction n generalizing p q with
  | zero => simp [SectionD.SourceRows.labels,gen]
  | succ n ih =>
    rw [SectionD.SourceRows.labels,ih]
    apply List.ext_getElem (by simp <;> omega)
    intro j h1 h2
    match j with
    | 0 => simp [gen]
    | 1 => simp [gen] <;> omega
    | j+2 =>
      simp only [List.getElem_cons_succ,List.getElem_ofFn,gen]
      repeat' split
      all_goals first | rfl | omega | (simp <;> omega)

/-- The vertex labels used by the constructor: roots `0,1,2`, source `A_j = 285+j`. -/
def act (u : Nat) : Nat := if u<3 then u else 282+u

/-- The labelled source faces of the model, in the model's face numbering. -/
def faceLabel (N f : Nat) : Nat × Nat × Nat := gen 2 285 N f

/-- **Grounding.** The model's faces `0..2N` are, in order, exactly the source
faces emitted by the constructor (`SourceRows.labels 2 285 N`). -/
theorem faceLabels_actual (N : Nat) :
    List.ofFn (fun f : Fin (2*N+1) => faceLabel N f.val)=SectionD.SourceRows.labels 2 285 N :=
  (labels_gen 2 285 N).symm

def Corner (v : Nat) (t : Nat × Nat × Nat) : Prop := v=t.1 ∨ v=t.2.1 ∨ v=t.2.2

/-- **Grounding of the labels.** For every source-internal label `3i+k`, both of
its actual endpoints are corners of exactly the two model faces `patchEnds N i k`
(which are distinct), and of no other source face. -/
theorem label_incidence (N i k : Nat) (hi : i<N) (hk : k<3) :
    (patchEnds N i k).1≠(patchEnds N i k).2 ∧
    (patchEnds N i k).1≤2*N ∧ (patchEnds N i k).2≤2*N ∧
    ∀f, f≤2*N → (Corner (act (primEnds i k).1) (faceLabel N f) ∧
      Corner (act (primEnds i k).2) (faceLabel N f) ↔
      f=(patchEnds N i k).1 ∨ f=(patchEnds N i k).2) := by
  rw [patchEnds_explicit N i k hi]
  refine ⟨?_,?_,?_,fun f hf => ?_⟩
  · repeat' split
    all_goals simp <;> omega
  · repeat' split
    all_goals simp <;> omega
  · repeat' split
    all_goals simp <;> omega
  · unfold Corner faceLabel gen act primEnds
    have hk3 : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases hk3 with rfl|rfl|rfl <;> simp <;> (repeat' split) <;> simp_all <;> omega

/-- All words of length `n`. -/
def allWords : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (allWords n).flatMap (fun w => [false::w,true::w])


theorem tree_count_three : ((allWords 9).filter (fun S => run S==.sf)).length=41 := by
  decide +kernel

theorem tree_count_four : ((allWords 12).filter (fun S => run S==.sf)).length=153 := by
  decide +kernel

end ConvexUnfolding.SectionG.SourcePatchLabels
