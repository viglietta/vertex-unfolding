module

public import ConvexUnfolding.Machines.Verifier.Loops
public import ConvexUnfolding.Machines.Verifier.BoundedSyntax
public import ConvexUnfolding.Machines.Verifier.CountingWitness
import Lean.Elab.Tactic.Omega

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Exact pure semantics of the concrete CNS verifier's literal and clause loops.
Only the actual source/certificate registers and accumulated clause truth are
projected; no clean-store or runtime premise enters these parser identities.
-/

@[expose] public section
namespace ConvexUnfolding.CNSVerifier.Full

open Complexity
open Complexity.StackMachine (set)
open ConvexUnfolding.BinaryTarget (readMany)
open ConvexUnfolding.MachineCounting (wordAssignment satWordCheck)

structure LView where
  input : Word
  witness : Word
  truth : Bool

def literalView (r : Store) : LView := ⟨r source,r certificate,!(r flag).isEmpty⟩

def iterateView {S : Type} (process : S → Option S) : Nat → S → Option S
  | 0,s => some s
  | n+1,s => (process s).bind (iterateView process n)

theorem map_iterations_view {S : Type} (j : Reg) (process : Store → Option Store)
    (project : Store → S) (stepView : S → Option S)
    (hset : ∀ r xs, project (set r j xs)=project r)
    (hstep : ∀ r, Option.map project (process r)=stepView (project r))
    (n : Nat) (r : Store) :
    Option.map project (iterations j process n r)=iterateView stepView n (project r) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    let r₁ := set r j (unary n)
    have hv := hstep r₁
    rw [hset] at hv
    cases hp : process r₁ with
    | none =>
      have hx : stepView (project r)=none := by simpa [hp] using hv.symm
      simp only [iterations,iterateView]
      change Option.map project ((process r₁).bind _)=(stepView (project r)).bind _
      rw [hp,hx]
      rfl
    | some mid =>
      have hx : stepView (project r)=some (project mid) := by simpa [hp] using hv.symm
      simp only [iterations,iterateView]
      change Option.map project ((process r₁).bind _)=(stepView (project r)).bind _
      rw [hp,hx]
      exact ih mid

def literalViewStep (B : Nat) (s : LView) : Option LView := do
  let (l,tail) ← parseLiteralBounded B s.witness.length s.input
  pure ⟨tail,s.witness,SAT.evalLiteral (wordAssignment s.witness) l || s.truth⟩

theorem literalFinish_view (B : Nat) (r : Store) (l : SAT.Literal) (tail : Word) :
    literalView (literalFinish B r l tail)=
      ⟨tail,r certificate,SAT.evalLiteral (wordAssignment (r certificate)) l || !(r flag).isEmpty⟩ := by
  cases l with
  | mk n positive =>
    cases hv : SAT.evalLiteral (wordAssignment (r certificate)) ⟨n,positive⟩ <;>
      simp [literalView,literalFinish,literalValue,hv]

theorem literalStep_view (B : Nat) (r : Store) :
    Option.map literalView (literalStep B r)=literalViewStep B (literalView r) := by
  change Option.map literalView (literalStep B r)=(do
    let (l,tail) ← parseLiteralBounded B (r certificate).length (r source)
    pure (⟨tail,r certificate,SAT.evalLiteral (wordAssignment (r certificate)) l ||
      !(r flag).isEmpty⟩ : LView))
  cases hr : r source with
  | nil => simp [literalStep,parseLiteralBounded,hr]
  | cons negative bits =>
    cases hd : decodeBounded B bits with
    | none => simp [literalStep,parseLiteralBounded,hr,hd]
    | some pair =>
      rcases pair with ⟨n,tail⟩
      by_cases hn : n<(r certificate).length
      · simp [literalStep,parseLiteralBounded,hr,hd,hn,literalFinish_view]
      · simp [literalStep,parseLiteralBounded,hr,hd,hn]

theorem iterate_literalView (B n : Nat) (s : LView) :
    iterateView (literalViewStep B) n s =
      (readMany (parseLiteralBounded B s.witness.length) n s.input).map
        (fun p => (⟨p.2,s.witness,SAT.evalClause (wordAssignment s.witness) p.1 || s.truth⟩ : LView)) := by
  induction n generalizing s with
  | zero => cases s; simp [iterateView,readMany,SAT.evalClause]
  | succ n ih =>
    cases hp : parseLiteralBounded B s.witness.length s.input with
    | none => simp [iterateView,literalViewStep,readMany,hp]
    | some pair =>
      rcases pair with ⟨l,tail⟩
      simp only [iterateView,literalViewStep,hp]
      change iterateView (literalViewStep B) n
        ⟨tail,s.witness,SAT.evalLiteral (wordAssignment s.witness) l || s.truth⟩ = _
      rw [ih]
      cases ht : readMany (parseLiteralBounded B s.witness.length) n tail with
      | none => simp [readMany,hp,ht]
      | some pair =>
        rcases pair with ⟨ls,last⟩
        have hwhole : readMany (parseLiteralBounded B s.witness.length) (n+1) s.input=
            some (l::ls,last) := by simp [readMany,hp,ht]
        rw [hwhole]
        have he : (SAT.evalClause (wordAssignment s.witness) ls ||
            (SAT.evalLiteral (wordAssignment s.witness) l || s.truth)) =
            ((SAT.evalLiteral (wordAssignment s.witness) l || SAT.evalClause (wordAssignment s.witness) ls) || s.truth) := by
          cases SAT.evalLiteral (wordAssignment s.witness) l <;>
            cases SAT.evalClause (wordAssignment s.witness) ls <;> cases s.truth <;> rfl
        simpa only [Option.map_some,SAT.evalClause,List.any_cons] using
          congrArg (fun t => some (LView.mk last s.witness t)) he

theorem literalSteps_view (B n : Nat) (r : Store) :
    Option.map literalView (literalSteps B n r)=
      (readMany (parseLiteralBounded B (r certificate).length) n (r source)).map
        (fun p => (⟨p.2,r certificate,SAT.evalClause (wordAssignment (r certificate)) p.1 ||
          !(r flag).isEmpty⟩ : LView)) := by
  have hh := map_iterations_view inner (literalStep B) literalView (literalViewStep B)
    (by intro r xs; simp [literalView]) (literalStep_view B) n r
  rw [iterate_literalView] at hh
  exact hh

def bodyView (r : Store) : Word × Word := (r source,r certificate)

def clauseViewStep (B : Nat) (s : Word × Word) : Option (Word × Word) := do
  let (c,tail) ← parseClauseBounded B s.2.length s.1
  if SAT.evalClause (wordAssignment s.2) c then some (tail,s.2) else none

theorem map_clause_filter (expected : Option Store) :
    Option.map bodyView (expected.bind (fun r => if (r flag).isEmpty then none else some r)) =
      (expected.map literalView).bind
        (fun v => if v.truth then some (v.input,v.witness) else none) := by
  cases expected with
  | none => rfl
  | some r =>
    change (if (r flag).isEmpty then none else some r).map bodyView =
      (if !(r flag).isEmpty then some (r source,r certificate) else none)
    cases hf : (r flag).isEmpty <;> rfl

theorem clauseStep_view (B : Nat) (r : Store) :
    Option.map bodyView (clauseStep B r)=clauseViewStep B (bodyView r) := by
  cases hd : decodeBounded B (r source) with
  | none => simp [clauseStep,clauseViewStep,parseClauseBounded,bodyView,hd]
  | some pair =>
    rcases pair with ⟨n,tail⟩
    let r₁ := countFinish B inner (set r flag []) n tail
    have hv := literalSteps_view B n r₁
    have hv' : Option.map literalView (literalSteps B n r₁)=
        (readMany (parseLiteralBounded B (r certificate).length) n tail).map
          (fun p => (⟨p.2,r certificate,SAT.evalClause (wordAssignment (r certificate)) p.1⟩ : LView)) := by
      simpa [r₁,countFinish] using hv
    simp only [clauseStep,clauseViewStep,parseClauseBounded,bodyView,hd]
    change Option.map bodyView ((literalSteps B n r₁).bind
        (fun q => if (q flag).isEmpty then none else some q)) =
      (readMany (parseLiteralBounded B (r certificate).length) n tail).bind
        (fun p => if SAT.evalClause (wordAssignment (r certificate)) p.1 then
          some (p.2,r certificate) else none)
    rw [map_clause_filter,hv']
    cases hp : readMany (parseLiteralBounded B (r certificate).length) n tail with
    | none => simp
    | some pair => rcases pair with ⟨c,rest⟩; simp

theorem iterate_clauseView (B n : Nat) (s : Word × Word) :
    iterateView (clauseViewStep B) n s =
      (readMany (parseClauseBounded B s.2.length) n s.1).bind
        (fun p => if satWordCheck p.1 s.2 then some (p.2,s.2) else none) := by
  induction n generalizing s with
  | zero => cases s; simp [iterateView,readMany,satWordCheck,SAT.evalCNF]
  | succ n ih =>
    cases hp : parseClauseBounded B s.2.length s.1 with
    | none => simp [iterateView,clauseViewStep,readMany,hp]
    | some pair =>
      rcases pair with ⟨c,tail⟩
      cases ht : readMany (parseClauseBounded B s.2.length) n tail with
      | none =>
        cases hc : SAT.evalClause (wordAssignment s.2) c <;>
          simp [iterateView,clauseViewStep,hp,hc,ih,readMany,ht]
      | some pair =>
        rcases pair with ⟨f,last⟩
        cases hc : SAT.evalClause (wordAssignment s.2) c <;>
          simp [iterateView,clauseViewStep,hp,hc,ih,readMany,ht,satWordCheck,SAT.evalCNF] at *

theorem clauseSteps_view (B n : Nat) (r : Store) :
    Option.map bodyView (clauseSteps B n r)=
      (readMany (parseClauseBounded B (r certificate).length) n (r source)).bind
        (fun p => if satWordCheck p.1 (r certificate) then some (p.2,r certificate) else none) := by
  have hh := map_iterations_view outer (clauseStep B) bodyView (clauseViewStep B)
    (by intro r xs; simp [bodyView]) (clauseStep_view B) n r
  rw [iterate_clauseView] at hh
  exact hh

theorem map_final_filter (expected : Option Store) :
    Option.map bodyView (expected.bind (fun r => if (r source).isEmpty then some r else none)) =
      (expected.map bodyView).bind (fun v => if v.1.isEmpty then some v else none) := by
  cases expected with
  | none => rfl
  | some r =>
    change (if (r source).isEmpty then some r else none).map bodyView =
      (if (r source).isEmpty then some (bodyView r) else none)
    cases hs : (r source).isEmpty <;> rfl

theorem bodyStep_view (B : Nat) (r : Store) :
    Option.map bodyView (bodyStep B r)=
      (parseCNFBounded B (r certificate).length (r source)).bind
        (fun p => if satWordCheck p.1 (r certificate) && p.2.isEmpty then
          some (p.2,r certificate) else none) := by
  cases hd : decodeBounded B (r source) with
  | none => simp [bodyStep,parseCNFBounded,hd]
  | some pair =>
    rcases pair with ⟨n,tail⟩
    let r₁ := countFinish B outer r n tail
    have hv := clauseSteps_view B n r₁
    have hv' : Option.map bodyView (clauseSteps B n r₁)=
        (readMany (parseClauseBounded B (r certificate).length) n tail).bind
          (fun p => if satWordCheck p.1 (r certificate) then some (p.2,r certificate) else none) := by
      simpa [r₁,countFinish] using hv
    simp only [bodyStep,parseCNFBounded,hd]
    change Option.map bodyView ((clauseSteps B n r₁).bind
        (fun q => if (q source).isEmpty then some q else none)) =
      (readMany (parseClauseBounded B (r certificate).length) n tail).bind
        (fun p => if satWordCheck p.1 (r certificate) && p.2.isEmpty then
          some (p.2,r certificate) else none)
    rw [map_final_filter,hv']
    cases hp : readMany (parseClauseBounded B (r certificate).length) n tail with
    | none => simp
    | some pair =>
      rcases pair with ⟨f,rest⟩
      cases hs : satWordCheck f (r certificate) <;> cases ht : rest.isEmpty <;> simp [hs]

/-- The exact actual body loop accepts precisely a completely consumed,
satisfied bounded CNS clause stream. This is a pure identity for every store;
it does not require any clean-store, boundedness, or machine-runtime premise. -/
theorem bodyStep_accept_iff (B : Nat) (r : Store) :
    (∃ out, bodyStep B r=some out) ↔
      ∃ f, parseCNFBounded B (r certificate).length (r source)=some (f,[]) ∧
        satWordCheck f (r certificate)=true := by
  have hv := bodyStep_view B r
  constructor
  · rintro ⟨out,hout⟩
    rw [hout,Option.map_some] at hv
    cases hp : parseCNFBounded B (r certificate).length (r source) with
    | none => simp [hp] at hv
    | some pair =>
      rcases pair with ⟨f,tail⟩
      have hc : (satWordCheck f (r certificate)=true ∧ tail=[]) ∧
          bodyView out=(tail,r certificate) := by simpa [hp] using hv
      have hsat := hc.1.1
      have htail := hc.1.2
      subst tail
      exact ⟨f,rfl,hsat⟩
  · rintro ⟨f,hp,hsat⟩
    have hm : Option.map bodyView (bodyStep B r)=some ([],r certificate) := by
      simpa [hp,hsat] using hv
    cases hh : bodyStep B r with
    | none => simp [hh] at hm
    | some out => exact ⟨out,rfl⟩

end ConvexUnfolding.CNSVerifier.Full
