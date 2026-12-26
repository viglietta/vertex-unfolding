module

public import ConvexUnfolding.Machines.Verifier.TokenRuntime

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Preserved bounds for successful CNS parsing and literal evaluation. The sum
of unread input length and accumulated clause flags never increases.
-/

@[expose] public section
namespace ConvexUnfolding.CNSVerifier.Full

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (set)

theorem Clean.counter {r : Store} (h : Clean r) (j : Reg)
    (hj : j=outer ∨ j=inner) (xs : Word) : Clean (set r j xs) := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6⟩
  rcases hj with rfl|rfl <;> constructor <;> simp_all

theorem Bounded.counter {B : Nat} {r : Store} (h : Bounded B r) (j : Reg)
    (hj : j=outer ∨ j=inner) (xs : Word) (hxs : xs.length≤B) : Bounded B (set r j xs) := by
  refine ⟨h.clean.counter j hj xs,?_,?_,?_,?_,?_,?_⟩
  · rcases hj with rfl|rfl <;> simpa using h.certificate_le
  · rcases hj with rfl|rfl <;> simpa using h.source_flag
  · rcases hj with rfl|rfl
    · simpa using hxs
    · simpa using h.outer_le
  · rcases hj with rfl|rfl
    · simpa using h.inner_le
    · simpa using hxs
  · rcases hj with rfl|rfl <;> simpa using h.budget_le
  · rcases hj with rfl|rfl <;> simpa using h.global_eq

theorem Clean.flag {r : Store} (h : Clean r) (xs : Word) : Clean (set r flag xs) := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6⟩
  constructor <;> simp_all

theorem Bounded.clear_flag {B : Nat} {r : Store} (h : Bounded B r) : Bounded B (set r flag []) := by
  refine ⟨h.clean.flag [],?_,?_,?_,?_,?_,?_⟩
  · simpa using h.certificate_le
  · simpa using h.source_le
  · simpa using h.outer_le
  · simpa using h.inner_le
  · simpa using h.budget_le
  · simpa using h.global_eq

theorem Clean.countFinish {r : Store} (h : Clean r) (B : Nat) (j : Reg)
    (hj : j=outer ∨ j=inner) (n : Nat) (tail : Word) : Clean (countFinish B j r n tail) := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6⟩
  rcases hj with rfl|rfl <;> constructor <;> simp_all [Full.countFinish]

theorem Bounded.countFinish {B : Nat} {r : Store} (h : Bounded B r) (j : Reg)
    (hj : j=outer ∨ j=inner) (n : Nat) (tail : Word)
    (hp : decodeBounded B (r source)=some (n,tail)) : Bounded B (countFinish B j r n tail) := by
  obtain ⟨hn,hs⟩:=decodeBounded_size B (r source) n tail hp
  refine ⟨h.clean.countFinish B j hj n tail,?_,?_,?_,?_,?_,?_⟩
  · rcases hj with rfl|rfl <;> simpa [Full.countFinish] using h.certificate_le
  · have hi:=h.source_flag
    have hout : tail.length+(r flag).length≤B := by omega
    rcases hj with rfl|rfl <;> simpa [Full.countFinish] using hout
  · rcases hj with rfl|rfl
    · simpa [Full.countFinish] using hn
    · simpa [Full.countFinish] using h.outer_le
  · rcases hj with rfl|rfl
    · simpa [Full.countFinish] using h.inner_le
    · simpa [Full.countFinish] using hn
  · rcases hj with rfl|rfl <;> simp [Full.countFinish]
  · rcases hj with rfl|rfl <;> simpa [Full.countFinish] using h.global_eq

theorem countStep_good (B : Nat) (j : Reg) (hj : j=outer ∨ j=inner)
    (r out : Store) (h : Bounded B r) (hp : countStep B j r=some out) :
    Bounded B out ∧ out certificate=r certificate := by
  cases hh : decodeBounded B (r source) with
  | none => simp [countStep,hh] at hp
  | some pair =>
    obtain ⟨n,tail⟩:=pair
    have he : countFinish B j r n tail=out := by simpa [countStep,hh] using hp
    subst out
    refine ⟨h.countFinish j hj n tail hh,?_⟩
    rcases hj with rfl|rfl <;> simp [Full.countFinish]

theorem Clean.literalFinish {r : Store} (h : Clean r) (B : Nat) (l : SAT.Literal) (tail : Word) :
    Clean (literalFinish B r l tail) := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6⟩
  constructor <;> simp_all [Full.literalFinish]

theorem Bounded.literalFinish {B : Nat} {r : Store} (h : Bounded B r)
    (negative : Bool) (bits : Word) (n : Nat) (tail : Word)
    (hr : r source=negative::bits) (hp : decodeBounded B bits=some (n,tail)) :
    Bounded B (literalFinish B r ⟨n,!negative⟩ tail) := by
  obtain ⟨hn,hs⟩:=decodeBounded_size B bits n tail hp
  refine ⟨h.clean.literalFinish B _ tail,?_,?_,?_,?_,?_,?_⟩
  · simpa [Full.literalFinish] using h.certificate_le
  · have hi:=h.source_flag
    simp only [hr,List.length_cons,flag] at hi
    simp only [Full.literalFinish,StackMachine.set_other _ (by decide : source≠flag),
      StackMachine.set_other _ (by decide : source≠budget),StackMachine.set_other _ (by decide : source≠work),
      StackMachine.set_other _ (by decide : source≠value),StackMachine.set_same,flag]
    split <;> (try simp only [List.length_cons]) <;> omega
  · simpa [Full.literalFinish] using h.outer_le
  · simpa [Full.literalFinish] using h.inner_le
  · simp [Full.literalFinish]
  · simpa [Full.literalFinish] using h.global_eq

theorem literalStep_good (B : Nat) (r out : Store) (h : Bounded B r)
    (hp : literalStep B r=some out) :
    Bounded B out ∧ out certificate=r certificate ∧ out outer=r outer ∧ out inner=r inner := by
  cases hr : r source with
  | nil => simp [literalStep,hr] at hp
  | cons negative bits =>
    cases hn : decodeBounded B bits with
    | none => simp [literalStep,hr,hn] at hp
    | some pair =>
      obtain ⟨n,tail⟩:=pair
      by_cases hv : n<(r certificate).length
      · have he : literalFinish B r ⟨n,!negative⟩ tail=out := by simpa [literalStep,hr,hn,hv] using hp
        subst out
        exact ⟨h.literalFinish negative bits n tail hr hn,by simp [Full.literalFinish],
          by simp [Full.literalFinish],by simp [Full.literalFinish]⟩
      · simp [literalStep,hr,hn,hv] at hp

end ConvexUnfolding.CNSVerifier.Full
