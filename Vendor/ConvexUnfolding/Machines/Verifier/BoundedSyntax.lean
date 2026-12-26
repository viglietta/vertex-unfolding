module

public import ConvexUnfolding.Machines.Verifier.Registers
import Lean.Elab.Tactic.Omega

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Exact literal CNS grammar for the bounded decoders used by the executed
verifier. Input-length guards on gamma values do not alter any successful
literal, clause, or formula parse in the stated length domain.
-/

@[expose] public section
namespace ConvexUnfolding.CNSVerifier.Full

open Complexity
open Complexity.SAT (Literal Clause CNF)
open ConvexUnfolding.BinaryTarget (NatSyntax SequenceSyntax readMany parseNat
  parseNat_iff_syntax parseNat_consumes readMany_iff_syntax)

def parseLiteralBounded (B n : Nat) : Word → Option (Literal × Word)
  | [] => none
  | negative::bits => do
    let (i,tail) ← decodeBounded B bits
    if i<n then some (⟨i,!negative⟩,tail) else none

def parseClauseBounded (B n : Nat) (bits : Word) : Option (Clause × Word) := do
  let (k,rest) ← decodeBounded B bits
  readMany (parseLiteralBounded B n) k rest

def parseCNFBounded (B n : Nat) (bits : Word) : Option (CNF × Word) := do
  let (k,rest) ← decodeBounded B bits
  readMany (parseClauseBounded B n) k rest

theorem option_eq_of_some_iff {A : Type} (x y : Option A)
    (h : ∀a, x=some a ↔ y=some a) : x=y := by
  cases x with
  | none =>
    cases hy : y with
    | none => rfl
    | some a => have hh := (h a).mpr hy; cases hh
  | some a => exact ((h a).mp rfl).symm

theorem parseLiteralBounded_some (B n : Nat) (hn : n≤B) (bits : Word)
    (l : Literal) (tail : Word) :
    parseLiteralBounded B n bits=some (l,tail) ↔
      BinarySource.parseLiteral n bits=some (l,tail) := by
  cases bits with
  | nil => simp [parseLiteralBounded,BinarySource.parseLiteral]
  | cons negative bits =>
    constructor
    · intro h
      unfold parseLiteralBounded at h
      obtain ⟨⟨i,last⟩,hd,h⟩ := Option.bind_eq_some_iff.mp h
      have hp := ((decodeBounded_correct B bits i last).mp hd).1
      simpa [BinarySource.parseLiteral,hp] using h
    · intro h
      unfold BinarySource.parseLiteral at h
      obtain ⟨⟨i,last⟩,hp,h⟩ := Option.bind_eq_some_iff.mp h
      dsimp at h
      by_cases hi : i<n
      · have hd := (decodeBounded_correct B bits i last).mpr ⟨hp,by omega⟩
        simpa [parseLiteralBounded,hd] using h
      · simp [hi] at h

theorem parseLiteralBounded_eq (B n : Nat) (hn : n≤B) :
    parseLiteralBounded B n=BinarySource.parseLiteral n := by
  funext bits
  apply option_eq_of_some_iff
  rintro ⟨l,tail⟩
  exact parseLiteralBounded_some B n hn bits l tail

theorem parseClauseBounded_iff_syntax (B n : Nat) (bits : Word)
    (hbits : bits.length≤B) (hn : n≤B) (c : Clause) (tail : Word) :
    parseClauseBounded B n bits=some (c,tail) ↔ BinarySource.ClauseSyntax n c bits tail := by
  constructor
  · intro h
    unfold parseClauseBounded at h
    obtain ⟨⟨k,rest⟩,hk,h⟩ := Option.bind_eq_some_iff.mp h
    dsimp at h
    rw [parseLiteralBounded_eq B n hn] at h
    obtain ⟨hlen,hs⟩ := (readMany_iff_syntax (BinarySource.parseLiteral n)
      (BinarySource.LiteralSyntax n) (BinarySource.parseLiteral_iff_syntax n) k rest c tail).mp h
    have hp := ((decodeBounded_correct B bits k rest).mp hk).1
    exact ⟨rest,by simpa [hlen] using (parseNat_iff_syntax bits k rest).mp hp,hs⟩
  · rintro ⟨rest,hk,hs⟩
    have hp := (parseNat_iff_syntax bits c.length rest).mpr hk
    have hcost := BinarySource.literal_sequence_cost n c rest tail hs
    have hcons := parseNat_consumes bits c.length rest hp
    have hc : c.length≤B := by omega
    have hd := (decodeBounded_correct B bits c.length rest).mpr ⟨hp,hc⟩
    have hr := (readMany_iff_syntax (BinarySource.parseLiteral n)
      (BinarySource.LiteralSyntax n) (BinarySource.parseLiteral_iff_syntax n)
      c.length rest c tail).mpr ⟨rfl,hs⟩
    simpa [parseClauseBounded,hd,parseLiteralBounded_eq B n hn] using hr

theorem parseClauseBounded_eq (B n : Nat) (bits : Word)
    (hbits : bits.length≤B) (hn : n≤B) :
    parseClauseBounded B n bits=BinarySource.parseClause n bits := by
  apply option_eq_of_some_iff
  rintro ⟨c,tail⟩
  exact (parseClauseBounded_iff_syntax B n bits hbits hn c tail).trans
    (BinarySource.parseClause_iff_syntax n bits c tail).symm

theorem readMany_clauses_eq (B n k : Nat) (bits : Word)
    (hbits : bits.length≤B) (hn : n≤B) :
    readMany (parseClauseBounded B n) k bits=readMany (BinarySource.parseClause n) k bits := by
  induction k generalizing bits with
  | zero => rfl
  | succ k ih =>
    simp only [readMany,parseClauseBounded_eq B n bits hbits hn]
    cases hp : BinarySource.parseClause n bits with
    | none => simp
    | some pair =>
      rcases pair with ⟨c,rest⟩
      have hs := (BinarySource.parseClause_iff_syntax n bits c rest).mp hp
      have hc := BinarySource.clause_cost n c bits rest hs
      have hr : rest.length≤B := by omega
      simp [ih rest hr]

theorem parseCNFBounded_iff_syntax (B n : Nat) (bits : Word)
    (hbits : bits.length≤B) (hn : n≤B) (f : CNF) (tail : Word) :
    parseCNFBounded B n bits=some (f,tail) ↔
      ∃s2, NatSyntax f.length bits s2 ∧ SequenceSyntax (BinarySource.ClauseSyntax n) f s2 tail := by
  constructor
  · intro h
    unfold parseCNFBounded at h
    obtain ⟨⟨k,s2⟩,hk,h⟩ := Option.bind_eq_some_iff.mp h
    dsimp at h
    have hp := ((decodeBounded_correct B bits k s2).mp hk).1
    have hc := parseNat_consumes bits k s2 hp
    have hlen : s2.length≤B := by omega
    rw [readMany_clauses_eq B n k s2 hlen hn] at h
    obtain ⟨hlength,hs⟩ := (readMany_iff_syntax (BinarySource.parseClause n)
      (BinarySource.ClauseSyntax n) (BinarySource.parseClause_iff_syntax n) k s2 f tail).mp h
    exact ⟨s2,by simpa [hlength] using (parseNat_iff_syntax bits k s2).mp hp,hs⟩
  · rintro ⟨s2,hk,hs⟩
    have hp := (parseNat_iff_syntax bits f.length s2).mpr hk
    have hcons := parseNat_consumes bits f.length s2 hp
    have hcost := BinarySource.clause_sequence_cost n f s2 tail hs
    have hlen : s2.length≤B := by omega
    have hkB : f.length≤B := by omega
    have hd := (decodeBounded_correct B bits f.length s2).mpr ⟨hp,hkB⟩
    have hr := (readMany_iff_syntax (BinarySource.parseClause n)
      (BinarySource.ClauseSyntax n) (BinarySource.parseClause_iff_syntax n)
      f.length s2 f tail).mpr ⟨rfl,hs⟩
    simpa [parseCNFBounded,hd,readMany_clauses_eq B n f.length s2 hlen hn] using hr

end ConvexUnfolding.CNSVerifier.Full
