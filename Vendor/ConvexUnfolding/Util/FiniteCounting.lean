module

public import ConvexUnfolding.Formula.TraceCounting
import Lean.Elab.Tactic.Omega

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Finite enumerations connect explicit solution bijections to numerical counts.
The assignment universe is exactly the pre-existing `FiniteSatSolution`: all
declared bits are counted, and all bits beyond the declaration are false.
-/

@[expose] public section

namespace ConvexUnfolding.MachineCounting

open Complexity
open ConvexUnfolding.CountingSource ConvexUnfolding.CountingBridge

theorem nodup_map_of_injective {α β : Type} (f : α → β)
    (hf : ∀ a b, f a = f b → a = b) (xs : List α) (hn : xs.Nodup) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp hn
    apply List.nodup_cons.mpr
    refine ⟨?_, ih hxs⟩
    intro h
    obtain ⟨b, hb, he⟩ := List.mem_map.mp h
    exact ha ((hf b a he) ▸ hb)

theorem bijection_list_length {α β : Type} (b : SolutionBijection α β)
    (xs : List α) (ys : List β) (hx : xs.Nodup) (hy : ys.Nodup)
    (hxc : ∀ a, a ∈ xs) (hyc : ∀ a, a ∈ ys) : xs.length = ys.length := by
  have hfi : ∀ a a', b.forward a = b.forward a' → a = a' := by
    intro a a' he
    have := congrArg b.backward he
    simpa only [b.backward_forward] using this
  have hbi : ∀ a a', b.backward a = b.backward a' → a = a' := by
    intro a a' he
    have := congrArg b.forward he
    simpa only [b.forward_backward] using this
  have hle := (nodup_map_of_injective b.forward hfi xs hx).length_le_of_subset
    (l₂ := ys) (by intro y _; exact hyc y)
  have hge := (nodup_map_of_injective b.backward hbi ys hy).length_le_of_subset
    (l₂ := xs) (by intro x _; exact hxc x)
  simp only [List.length_map] at hle hge
  omega

def solutions {α : Type} (check : α → Bool) : List α → List {a : α // check a = true}
  | [] => []
  | a :: xs => if h : check a = true then ⟨a, h⟩ :: solutions check xs else solutions check xs

theorem solutions_mem {α : Type} (check : α → Bool) (xs : List α)
    (a : {a : α // check a = true}) : a ∈ solutions check xs ↔ a.val ∈ xs := by
  induction xs with
  | nil => simp [solutions]
  | cons x xs ih =>
    by_cases hx : check x = true
    · simp only [solutions, hx, ↓reduceDIte, List.mem_cons, ih]
      constructor
      · rintro (he | h)
        · exact Or.inl (congrArg Subtype.val he)
        · exact Or.inr h
      · rintro (he | h)
        · exact Or.inl (Subtype.ext he)
        · exact Or.inr h
    · have hne : a.val ≠ x := by
        intro he
        exact hx (he ▸ a.property)
      simp [solutions, hx, ih, hne]

theorem solutions_nodup {α : Type} (check : α → Bool) (xs : List α) (hn : xs.Nodup) :
    (solutions check xs).Nodup := by
  induction xs with
  | nil => simp [solutions]
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
    by_cases hb : check a = true
    · simp only [solutions, hb, ↓reduceDIte]
      exact List.nodup_cons.mpr ⟨fun h => ha ((solutions_mem check xs _).mp h), ih ht⟩
    · simpa [solutions, hb] using ih ht

theorem solutions_length {α : Type} (check : α → Bool) (xs : List α) :
    (solutions check xs).length = (xs.filter check).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases hb : check a <;> simp [solutions, hb, ih]

def words : Nat → List Word
  | 0 => [[]]
  | n + 1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

def boundedWords : Nat → List Word
  | 0 => [[]]
  | n + 1 => [] :: ((boundedWords n).map (false :: ·) ++ (boundedWords n).map (true :: ·))

@[simp] theorem words_mem (n : Nat) (w : Word) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words, List.length_eq_zero_iff]
  | succ n ih => cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]

@[simp] theorem boundedWords_mem (n : Nat) (w : Word) : w ∈ boundedWords n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [boundedWords, List.length_eq_zero_iff]
  | succ n ih => cases w with
    | nil => simp [boundedWords]
    | cons b w => cases b <;> simp [boundedWords, ih]

theorem tagged_words_nodup (xs : List Word) (hn : xs.Nodup) :
    (xs.map (false :: ·) ++ xs.map (true :: ·)).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨nodup_map_of_injective _ (by intro a b he; exact List.cons.inj he |>.2) xs hn,
    nodup_map_of_injective _ (by intro a b he; exact List.cons.inj he |>.2) xs hn, ?_⟩
  intro a ha b hb he
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
  cases List.cons.inj he |>.1

theorem words_nodup (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih => exact tagged_words_nodup _ ih

theorem boundedWords_nodup (n : Nat) : (boundedWords n).Nodup := by
  induction n with
  | zero => simp [boundedWords]
  | succ n ih =>
    apply List.nodup_cons.mpr
    exact ⟨by simp, tagged_words_nodup _ ih⟩

theorem filter_map_length {α β : Type} (xs : List α) (f : α → β) (g : β → Bool) :
    ((xs.map f).filter g).length = (xs.filter (fun x => g (f x))).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : g (f a) <;> simp [h, ih]

theorem countWords_eq_filter (n : Nat) (check : Word → Bool) :
    countWords n check = ((words n).filter check).length := by
  induction n generalizing check with
  | zero => cases h : check [] <;> simp [countWords, sumWords, words, h]
  | succ n ih =>
    change countWords n (fun w => check (false :: w)) +
      countWords n (fun w => check (true :: w)) = _
    simp only [words, List.filter_append, List.length_append, filter_map_length]
    rw [ih, ih]

theorem countBounded_eq_filter (n : Nat) (check : Word → Bool) :
    countBounded n check = ((boundedWords n).filter check).length := by
  induction n generalizing check with
  | zero => cases h : check [] <;> simp [countBounded, sumBounded, boundedWords, h]
  | succ n ih =>
    rw [countBounded_succ]
    cases h : check [] <;>
      simp [boundedWords, h, List.filter_append, filter_map_length, ih, Nat.add_assoc, Nat.add_comm]

def wordAssignment (w : Word) : SAT.Assignment := fun i => w.getD i false

def assignmentWord (n : Nat) (a : SAT.Assignment) : Word := List.ofFn (fun i : Fin n => a i.val)

@[simp] theorem assignmentWord_length (n : Nat) (a : SAT.Assignment) :
    (assignmentWord n a).length = n := by simp [assignmentWord]

theorem wordAssignment_outside (w : Word) (i : Nat) (hi : w.length ≤ i) :
    wordAssignment w i = false := by
  simp [wordAssignment, List.getD, List.getElem?_eq_none hi]

theorem wordAssignment_assignmentWord (n : Nat) (a : SAT.Assignment)
    (hout : ∀ i, n ≤ i → a i = false) : wordAssignment (assignmentWord n a) = a := by
  funext i
  by_cases hi : i < n
  · simp [wordAssignment, assignmentWord, List.getD, hi]
  · rw [wordAssignment_outside _ _ (by simp; omega), hout _ (by omega)]

theorem wordAssignment_injective (n : Nat) (a b : Word) (ha : a.length = n) (hb : b.length = n)
    (h : wordAssignment a = wordAssignment b) : a = b := by
  apply List.ext_getElem (ha.trans hb.symm)
  intro i hi hj
  have he := congrFun h i
  simpa only [wordAssignment, List.getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.getD_some] using he

def satWordCheck (f : SAT.CNF) (w : Word) : Bool := SAT.evalCNF (wordAssignment w) f

def satCount (n : Nat) (f : SAT.CNF) : Nat := countWords n (satWordCheck f)

def sat_word_bijection (n : Nat) (f : SAT.CNF) :
    SolutionBijection {w : Word // w.length = n ∧ satWordCheck f w = true}
      (FiniteSatSolution n f) where
  forward w := ⟨wordAssignment w.val,
    (fun i hi => wordAssignment_outside w.val i (by rw [w.property.1]; exact hi)), w.property.2⟩
  backward a := ⟨assignmentWord n a.val, assignmentWord_length _ _, by
    simpa only [satWordCheck, wordAssignment_assignmentWord n a.val a.property.1] using a.property.2⟩
  backward_forward w := by
    apply Subtype.ext
    apply wordAssignment_injective n _ _ (assignmentWord_length _ _) w.property.1
    exact wordAssignment_assignmentWord n (wordAssignment w.val)
      (fun i hi => wordAssignment_outside w.val i (by rw [w.property.1]; exact hi))
  forward_backward a := Subtype.ext (wordAssignment_assignmentWord n a.val a.property.1)

def subtypeList {α : Type} (p : α → Prop) [DecidablePred p] : List α → List {a : α // p a}
  | [] => []
  | a :: xs => if h : p a then ⟨a, h⟩ :: subtypeList p xs else subtypeList p xs

theorem subtypeList_mem {α : Type} (p : α → Prop) [DecidablePred p]
    (xs : List α) (a : {a : α // p a}) : a ∈ subtypeList p xs ↔ a.val ∈ xs := by
  induction xs with
  | nil => simp [subtypeList]
  | cons x xs ih =>
    by_cases hx : p x
    · simp only [subtypeList, hx, ↓reduceDIte, List.mem_cons, ih]
      constructor
      · rintro (he | h)
        · exact Or.inl (congrArg Subtype.val he)
        · exact Or.inr h
      · rintro (he | h)
        · exact Or.inl (Subtype.ext he)
        · exact Or.inr h
    · have hne : a.val ≠ x := by
        intro he
        exact hx (he ▸ a.property)
      simp [subtypeList, hx, ih, hne]

theorem subtypeList_nodup {α : Type} (p : α → Prop) [DecidablePred p]
    (xs : List α) (hn : xs.Nodup) : (subtypeList p xs).Nodup := by
  induction xs with
  | nil => simp [subtypeList]
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
    by_cases hb : p a
    · simp only [subtypeList, hb, ↓reduceDIte]
      exact List.nodup_cons.mpr ⟨fun h => ha ((subtypeList_mem p xs _).mp h), ih ht⟩
    · simpa [subtypeList, hb] using ih ht

theorem subtypeList_length {α : Type} (p : α → Prop) [DecidablePred p]
    (check : α → Bool) (xs : List α) (h : ∀ a ∈ xs, p a ↔ check a = true) :
    (subtypeList p xs).length = (xs.filter check).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht : ∀ a ∈ xs, p a ↔ check a = true := by
      intro x hx
      exact h x (by simp [hx])
    by_cases hp : p a
    · simp [subtypeList, hp, ha.mp hp, ih ht]
    · have hc : check a = false := by
        cases hb : check a
        · rfl
        · exact False.elim (hp (ha.mpr hb))
      simp [subtypeList, hp, hc, ih ht]

def exactSolutionList (n : Nat) (check : Word → Bool) :=
  subtypeList (fun w : Word => w.length = n ∧ check w = true) (words n)

def boundedSolutionList (n : Nat) (check : Word → Bool) :=
  subtypeList (fun w : Word => w.length ≤ n ∧ check w = true) (boundedWords n)

theorem exactSolutionList_length (n : Nat) (check : Word → Bool) :
    (exactSolutionList n check).length = countWords n check := by
  rw [countWords_eq_filter]
  apply subtypeList_length
  intro w hw
  simp only [(words_mem n w).mp hw, true_and]

theorem boundedSolutionList_length (n : Nat) (check : Word → Bool) :
    (boundedSolutionList n check).length = countBounded n check := by
  rw [countBounded_eq_filter]
  apply subtypeList_length
  intro w hw
  simp only [(boundedWords_mem n w).mp hw, true_and]

/-- Any explicit bijection between fixed-length accepted word universes gives
literal equality of the existing numerical `countWords` function. -/
theorem countWords_bijection (m n : Nat) (p q : Word → Bool)
    (b : SolutionBijection {w : Word // w.length = m ∧ p w = true}
      {w : Word // w.length = n ∧ q w = true}) : countWords m p = countWords n q := by
  rw [← exactSolutionList_length, ← exactSolutionList_length]
  apply bijection_list_length b
  · exact subtypeList_nodup _ _ (words_nodup m)
  · exact subtypeList_nodup _ _ (words_nodup n)
  · intro a
    exact (subtypeList_mem _ _ a).mpr ((words_mem _ _).mpr a.property.1)
  · intro a
    exact (subtypeList_mem _ _ a).mpr ((words_mem _ _).mpr a.property.1)

theorem countBounded_countWords_bijection (m n : Nat) (p q : Word → Bool)
    (b : SolutionBijection {w : Word // w.length ≤ m ∧ p w = true}
      {w : Word // w.length = n ∧ q w = true}) : countBounded m p = countWords n q := by
  rw [← boundedSolutionList_length, ← exactSolutionList_length]
  apply bijection_list_length b
  · exact subtypeList_nodup _ _ (boundedWords_nodup m)
  · exact subtypeList_nodup _ _ (words_nodup n)
  · intro a
    exact (subtypeList_mem _ _ a).mpr ((boundedWords_mem _ _).mpr a.property.1)
  · intro a
    exact (subtypeList_mem _ _ a).mpr ((words_mem _ _).mpr a.property.1)

theorem bounded_bijection_satCount (bound n : Nat) (check : Word → Bool) (f : SAT.CNF)
    (b : SolutionBijection {w : Word // w.length ≤ bound ∧ check w = true}
      (FiniteSatSolution n f)) : countBounded bound check = satCount n f :=
  countBounded_countWords_bijection bound n check (satWordCheck f)
    (bijectionTrans b (bijectionSymm (sat_word_bijection n f)))

/-- Numerical counting Cook--Levin for the unchanged registered nondeterministic
machine. The actual compiled emitter is polynomial time and its exact finite
assignment count equals the original distinct-instruction path tree. -/
theorem registered_pathCount_cookLevin (M : NMachine) (wc wk : Nat) :
    ∃ rc rk,
      PolyTime (CookLevinEmitter.verifierWord (traceVerifierMachine M) wc wk rc rk) ∧
      PolynomialBound (verifierVariables (traceVerifierMachine M) wc wk rc rk) ∧
      ∀ input, satCount
        (verifierVariables (traceVerifierMachine M) wc wk rc rk input.length)
        (emittedCNF (traceVerifierMachine M) wc wk rc rk input) =
          pathCount M (powerBound wc wk input.length) M.start (Tape.ofInput input) := by
  obtain ⟨rc, rk, hp, hv, hb⟩ := registered_trace_parsimonious M wc wk
  refine ⟨rc, rk, hp, hv, ?_⟩
  intro input
  obtain ⟨b⟩ := hb input
  have he := bounded_bijection_satCount _ _ _ _ b
  rw [countBounded_traceAccept] at he
  exact he.symm

end ConvexUnfolding.MachineCounting
