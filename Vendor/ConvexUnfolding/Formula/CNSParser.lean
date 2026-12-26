module

public import ConvexUnfolding.Input.BinaryParserSyntax
public import ConvexUnfolding.Formula.CountingSimplePadding

/-!
# Literal CNS-v1 source words

Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0. The parser, header, unary declaration, gamma counts,
signs, index guards and empty suffix are the literal source format.
The independent grammar contains no calls to the parser. These results do not
claim a machine runtime or a geometric construction theorem.
-/

@[expose] public section

namespace ConvexUnfolding.BinarySource

open Complexity.SAT ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SATEncoding ConvexUnfolding.CountingCNF

abbrev Word := Complexity.Word

structure Source where
  variables : Nat
  clauses : CNF
deriving DecidableEq, Repr

def magic : Word := "01000011010011100101001100000001".toList.map (·=='1')
theorem magic_length : magic.length=32 := by decide +kernel

def parseUnary : Word → Option (Nat × Word)
  | [] => none
  | false::bits => some (0,bits)
  | true::bits => (parseUnary bits).map fun p => (p.1+1,p.2)

def UnarySyntax (n : Nat) (bits tail : Word) : Prop :=
  bits=List.replicate n true ++ false::tail

theorem parseUnary_iff_syntax (bits : Word) (n : Nat) (tail : Word) :
    parseUnary bits=some (n,tail) ↔ UnarySyntax n bits tail := by
  induction bits generalizing n tail with
  | nil => simp [parseUnary,UnarySyntax]
  | cons b bits ih =>
    cases b with
    | false => cases n <;> simp [parseUnary,UnarySyntax,List.replicate_succ]
    | true =>
      constructor
      · intro h
        cases hp : parseUnary bits with
        | none => simp [parseUnary,hp] at h
        | some pair =>
          rcases pair with ⟨k,t⟩
          have he : k+1=n ∧ t=tail := by simpa [parseUnary,hp] using h
          rcases he with ⟨rfl,rfl⟩
          have hs := (ih k t).mp hp
          simpa [UnarySyntax,List.replicate_succ] using congrArg (true::·) hs
      · intro h
        cases n with
        | zero => simp [UnarySyntax] at h
        | succ n =>
          have hs : UnarySyntax n bits tail := by
            simpa [UnarySyntax,List.replicate_succ] using h
          simp [parseUnary,(ih n tail).mpr hs]

def parseLiteral (n : Nat) : Word → Option (Literal × Word)
  | [] => none
  | negative::bits => do
    let (i,tail) ← parseNat bits
    if i<n then some (⟨i,!negative⟩,tail) else none

def LiteralSyntax (n : Nat) (l : Literal) (bits tail : Word) : Prop :=
  ∃ rest, bits=(!l.positive)::rest ∧ NatSyntax l.var rest tail ∧ l.var<n

theorem parseLiteral_iff_syntax (n : Nat) (bits : Word) (l : Literal) (tail : Word) :
    parseLiteral n bits=some (l,tail) ↔ LiteralSyntax n l bits tail := by
  constructor
  · intro h
    cases bits with
    | nil => simp [parseLiteral] at h
    | cons negative bits =>
      unfold parseLiteral at h
      obtain ⟨⟨i,last⟩,hi,h⟩ := Option.bind_eq_some_iff.mp h
      dsimp at h
      split at h
      next hb =>
        cases Option.some.inj h
        exact ⟨bits,by simp,(parseNat_iff_syntax bits i tail).mp hi,hb⟩
      next => simp at h
  · rintro ⟨rest,rfl,hs,hb⟩
    have hp := (parseNat_iff_syntax rest l.var tail).mpr hs
    cases l
    simp [parseLiteral,hp,hb]

theorem literal_cost (n : Nat) (l : Literal) (bits tail : Word)
    (h : LiteralSyntax n l bits tail) : tail.length+2≤bits.length := by
  obtain ⟨rest,rfl,hs,_⟩ := h
  have hp := parseNat_consumes rest l.var tail ((parseNat_iff_syntax ..).mpr hs)
  simp only [List.length_cons]
  omega

theorem literal_sequence_cost (n : Nat) (c : Clause) (bits tail : Word)
    (h : SequenceSyntax (LiteralSyntax n) c bits tail) :
    tail.length+2*c.length≤bits.length := by
  induction h with
  | nil bits => simp
  | @cons l ls bits middle tail hl hls ih =>
    have := literal_cost n l bits middle hl
    simp only [List.length_cons]
    omega

def parseClause (n : Nat) (bits : Word) : Option (Clause × Word) := do
  let (k,rest) ← parseNat bits
  if k≤rest.length/2 then BinaryTarget.readMany (parseLiteral n) k rest else none

def ClauseSyntax (n : Nat) (c : Clause) (bits tail : Word) : Prop :=
  ∃ rest, NatSyntax c.length bits rest ∧ SequenceSyntax (LiteralSyntax n) c rest tail

theorem parseClause_iff_syntax (n : Nat) (bits : Word) (c : Clause) (tail : Word) :
    parseClause n bits=some (c,tail) ↔ ClauseSyntax n c bits tail := by
  constructor
  · intro h
    unfold parseClause at h
    obtain ⟨⟨k,rest⟩,hk,h⟩ := Option.bind_eq_some_iff.mp h
    dsimp at h
    split at h
    next hb =>
      obtain ⟨hlen,hs⟩ := (readMany_iff_syntax (parseLiteral n) (LiteralSyntax n)
        (parseLiteral_iff_syntax n) k rest c tail).mp h
      exact ⟨rest,by simpa [hlen] using (parseNat_iff_syntax bits k rest).mp hk,hs⟩
    next => simp at h
  · rintro ⟨rest,hk,hs⟩
    have hp := (parseNat_iff_syntax bits c.length rest).mpr hk
    have hr := (readMany_iff_syntax (parseLiteral n) (LiteralSyntax n)
      (parseLiteral_iff_syntax n) c.length rest c tail).mpr ⟨rfl,hs⟩
    have hcost := literal_sequence_cost n c rest tail hs
    have hb : c.length≤rest.length/2 := by omega
    simp [parseClause,hp,hb,hr]

theorem clause_cost (n : Nat) (c : Clause) (bits tail : Word)
    (h : ClauseSyntax n c bits tail) : tail.length+1+2*c.length≤bits.length := by
  obtain ⟨rest,hk,hs⟩ := h
  have hc := literal_sequence_cost n c rest tail hs
  have hn := parseNat_consumes bits c.length rest ((parseNat_iff_syntax ..).mpr hk)
  omega

theorem clause_sequence_cost (n : Nat) (f : CNF) (bits tail : Word)
    (h : SequenceSyntax (ClauseSyntax n) f bits tail) :
    tail.length+f.length+2*literalCount f≤bits.length := by
  induction h with
  | nil bits => simp [literalCount]
  | @cons c cs bits middle tail hc hcs ih =>
    have := clause_cost n c bits middle hc
    simp only [List.length_cons,literalCount,List.map_cons,List.sum_cons] at *
    omega

theorem literal_sequence_below (n : Nat) (c : Clause) (bits tail : Word)
    (h : SequenceSyntax (LiteralSyntax n) c bits tail) : ClauseBelow n c := by
  induction h with
  | nil bits => simp [ClauseBelow]
  | @cons l ls bits middle tail hl hls ih =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · exact hl.choose_spec.2.2
    · exact ih k hk

theorem clause_sequence_covers (n : Nat) (f : CNF) (bits tail : Word)
    (h : SequenceSyntax (ClauseSyntax n) f bits tail) : Covers (List.range n) f := by
  induction h with
  | nil bits => intro c hc; simp at hc
  | @cons c cs bits middle tail hc hcs ih =>
    intro d hd l hl
    rcases List.mem_cons.mp hd with rfl|hd
    · obtain ⟨rest,_,hs⟩ := hc
      exact List.mem_range.mpr (literal_sequence_below n d rest middle hs l hl)
    · exact ih d hd l hl

def parse (bits : Word) : Option Source := do
  if bits.take 32=magic then do
    let (n,s1) ← parseUnary (bits.drop 32)
    let (count,s2) ← parseNat s1
    if count≤s2.length then do
      let (clauses,tail) ← BinaryTarget.readMany (parseClause n) count s2
      if tail=[] then some ⟨n,clauses⟩ else none
    else none
  else none

def CNSSyntax (source : Source) (bits : Word) : Prop :=
  ∃ s0 s1 s2, bits=magic++s0 ∧ UnarySyntax source.variables s0 s1 ∧
    NatSyntax source.clauses.length s1 s2 ∧
    SequenceSyntax (ClauseSyntax source.variables) source.clauses s2 []

theorem parse_iff_syntax (bits : Word) (source : Source) :
    parse bits=some source ↔ CNSSyntax source bits := by
  constructor
  · intro h
    unfold parse at h
    split at h
    next hm =>
      obtain ⟨⟨n,s1⟩,hn,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨count,s2⟩,hc,h⟩ := Option.bind_eq_some_iff.mp h
      dsimp at h
      split at h
      next hb =>
        obtain ⟨⟨clauses,tail⟩,hf,h⟩ := Option.bind_eq_some_iff.mp h
        dsimp at h
        split at h
        next ht =>
          cases Option.some.inj h
          subst tail
          obtain ⟨hlen,hs⟩ := (readMany_iff_syntax (parseClause n) (ClauseSyntax n)
            (parseClause_iff_syntax n) count s2 clauses []).mp hf
          refine ⟨bits.drop 32,s1,s2,?_,(parseUnary_iff_syntax ..).mp hn,?_,hs⟩
          · simpa only [hm] using (List.take_append_drop 32 bits).symm
          · simpa only [hlen] using (parseNat_iff_syntax ..).mp hc
        next => simp at h
      next => simp at h
    next => simp at h
  · rintro ⟨s0,s1,s2,rfl,hn,hc,hf⟩
    have hn' := (parseUnary_iff_syntax ..).mpr hn
    have hc' := (parseNat_iff_syntax ..).mpr hc
    have hf' := (readMany_iff_syntax (parseClause source.variables)
      (ClauseSyntax source.variables) (parseClause_iff_syntax source.variables)
      source.clauses.length s2 source.clauses []).mpr ⟨rfl,hf⟩
    have cost := clause_sequence_cost source.variables source.clauses s2 [] hf
    have hb : source.clauses.length≤s2.length := by omega
    have ht : (magic++s0).take 32=magic := List.take_left' magic_length
    have hd : (magic++s0).drop 32=s0 := List.drop_left' magic_length
    cases source
    simp [parse,ht,hd,hn',hc',hf',hb]

theorem parse_covers (bits : Word) (source : Source) (h : parse bits=some source) :
    Covers (List.range source.variables) source.clauses := by
  obtain ⟨_,_,s2,_,_,_,hf⟩ := (parse_iff_syntax bits source).mp h
  exact clause_sequence_covers source.variables source.clauses s2 [] hf

/-- The exact wire format pays for declared unused variables as well as literals. -/
theorem parse_size_bound (bits : Word) (source : Source) (h : parse bits=some source) :
    34+source.variables+source.clauses.length+2*literalCount source.clauses≤bits.length := by
  obtain ⟨s0,s1,s2,rfl,hn,hc,hf⟩ := (parse_iff_syntax bits source).mp h
  have hcount := parseNat_consumes s1 source.clauses.length s2
    ((parseNat_iff_syntax ..).mpr hc)
  have hformula := clause_sequence_cost source.variables source.clauses s2 [] hf
  rw [UnarySyntax] at hn
  simp only [List.length_append,magic_length,hn,List.length_replicate,List.length_cons]
  simp only [List.length_nil] at hformula
  omega

theorem syntax_unique (bits : Word) (a b : Source)
    (ha : CNSSyntax a bits) (hb : CNSSyntax b bits) : a=b :=
  Option.some.inj (((parse_iff_syntax bits a).mpr ha).symm.trans
    ((parse_iff_syntax bits b).mpr hb))

theorem parse_none_iff (bits : Word) : parse bits=none ↔ ∀s, ¬CNSSyntax s bits := by
  constructor
  · intro hn s hs
    have hp := (parse_iff_syntax bits s).mpr hs
    simp [hn] at hp
  · intro h
    cases hp : parse bits with
    | none => rfl
    | some s => exact False.elim (h s ((parse_iff_syntax bits s).mp hp))

end ConvexUnfolding.BinarySource
