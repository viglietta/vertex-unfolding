module

public import ConvexUnfolding.Polyhedron.Generator.HistoryPlan

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# A one-pass label run

`labelStep` reads the facet at the address, then rebuilds the list with `take`, `append` and
`drop`; in a long run the kernel walks a growing stack of these lazy layers. `stepAt` does the
lookup and the replacement in one pass, so the rebuilt prefix is a plain list. `labelRunF` is the
run made of such steps (`labelRunF_eq`), and `labelsEq` compares two label lists by `Nat.beq`
(`labelRun_of_check` turns an accepted comparison into the equation of a run).
-/

@[expose] public section
namespace ConvexUnfolding.SectionC.HistoryPlan
open CyclicHistory

/-- Replace the facet at position `i` by the three children of `p`, if it is `p` up to `t`. -/
noncomputable def stepAt (t : Turn) (p : Labels) (v : Nat) (fs : List Labels) : Nat → Option (List Labels) :=
  List.rec (motive := fun _ => Nat → Option (List Labels)) (fun _ => none)
    (fun f fs ih i => Nat.rec (motive := fun _ => Option (List Labels))
      (if rotateLabels t f = p then some (children p v ++ fs) else none)
      (fun m _ => (ih m).map (f :: ·)) i) fs

theorem stepAt_nil (t : Turn) (p : Labels) (v i : Nat) : stepAt t p v [] i = none := rfl

theorem stepAt_zero (t : Turn) (p : Labels) (v : Nat) (f : Labels) (fs : List Labels) :
    stepAt t p v (f::fs) 0 = if rotateLabels t f = p then some (children p v ++ fs) else none :=
  rfl

theorem stepAt_succ (t : Turn) (p : Labels) (v : Nat) (f : Labels) (fs : List Labels) (m : Nat) :
    stepAt t p v (f::fs) (m+1) = (stepAt t p v fs m).map (f :: ·) := rfl

theorem stepAt_eq (t : Turn) (p : Labels) (v : Nat) :
    ∀ (fs : List Labels) (i : Nat), stepAt t p v fs i = labelStep fs ⟨i, t, p, v⟩
  | [], i => by simp [stepAt_nil, labelStep]
  | f::fs, 0 => by
    rw [stepAt_zero]
    by_cases h : rotateLabels t f = p <;> simp [labelStep, h]
  | f::fs, m+1 => by
    rw [stepAt_succ, stepAt_eq t p v fs m]
    simp only [labelStep, List.getElem?_cons_succ, List.take_succ_cons, List.drop_succ_cons]
    cases fs[m]? with
    | none => rfl
    | some g => by_cases h : rotateLabels t g = p <;> simp [h]

/-- `labelRun`, made of `stepAt` steps. -/
noncomputable def labelRunF (fs : List Labels) (as : List Address) : Option (List Labels) :=
  List.rec (motive := fun _ => List Labels → Option (List Labels)) (fun fs => some fs)
    (fun a _ ih fs => match stepAt a.turn a.parent a.vertex fs a.facetIndex with
      | some fs' => ih fs'
      | none => none) as fs

theorem labelRunF_cons (fs : List Labels) (a : Address) (as : List Address) :
    labelRunF fs (a::as) = match stepAt a.turn a.parent a.vertex fs a.facetIndex with
      | some fs' => labelRunF fs' as
      | none => none := rfl

theorem labelRunF_eq : ∀ (as : List Address) (fs : List Labels), labelRunF fs as = labelRun fs as
  | [], fs => rfl
  | a::as, fs => by
    rw [labelRunF_cons, show stepAt a.turn a.parent a.vertex fs a.facetIndex = labelStep fs a from
      stepAt_eq _ _ _ _ _]
    simp only [labelRun]
    cases labelStep fs a with
    | none => rfl
    | some fs' => exact labelRunF_eq as fs'

/-- Equality of label lists, by `Nat.beq`. -/
noncomputable def labelsEq (l m : List Labels) : Bool :=
  List.rec (motive := fun _ => List Labels → Bool)
    (fun m => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) m)
    (fun a _ ih m => List.rec (motive := fun _ => Bool) false
      (fun b bs _ => Nat.beq a.1 b.1 && Nat.beq a.2.1 b.2.1 && Nat.beq a.2.2 b.2.2 && ih bs) m) l m

theorem labelsEq_cons (a b : Labels) (l m : List Labels) :
    labelsEq (a::l) (b::m) =
      (Nat.beq a.1 b.1 && Nat.beq a.2.1 b.2.1 && Nat.beq a.2.2 b.2.2 && labelsEq l m) := rfl

theorem labelsEq_sound : ∀ (l m : List Labels), labelsEq l m = true → l = m
  | [], [], _ => rfl
  | [], _::_, h => by cases h
  | _::_, [], h => by cases h
  | a::l, b::m, h => by
    rw [labelsEq_cons] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have e := labelsEq_sound l m h4
    obtain ⟨a1, a2, a3⟩ := a
    obtain ⟨b1, b2, b3⟩ := b
    simp only at h1 h2 h3
    rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3, e]

/-- An accepted comparison of the one-pass run gives the equation of the run. -/
theorem labelRun_of_check (fs out : List Labels) (as : List Address)
    (h : (match labelRunF fs as with
      | some r => labelsEq r out
      | none => false) = true) : labelRun fs as = some out := by
  rw [← labelRunF_eq]
  revert h
  cases labelRunF fs as with
  | none => intro h; cases h
  | some r => intro h; rw [labelsEq_sound r out h]

end ConvexUnfolding.SectionC.HistoryPlan
