module

public import ConvexUnfolding.Formula.CNSCounting

/-!
# Literal binary source serializer and exact parser round trip

Copyright (c) 2026 Robert D. Barish.
Apache-2.0. Elias gamma is constructed from actual binary division, not from
an assumed token. Encoding retains the declared variable count and exact
literal/variable order. Registered single-tape serialization runtime is separate.
-/

@[expose] public section
namespace ConvexUnfolding.BinarySource

open Complexity.SAT ConvexUnfolding.BinaryTarget ConvexUnfolding.SATEncoding

/-- Binary digits after the leading one, for a positive input. -/
def binaryTail (n : Nat) : Word :=
  if n≤1 then [] else binaryTail (n/2) ++ [decide (n%2=1)]
termination_by n

theorem evalBits_append (a : Nat) (front tail : Word) :
    evalBits a (front++tail)=evalBits (evalBits a front) tail := by
  induction front generalizing a with
  | nil => rfl
  | cons b bs ih => exact ih (2*a+bitValue b)

theorem binaryTail_value (n : Nat) (hn : 0<n) : evalBits 1 (binaryTail n)=n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hs : n≤1
    · have he : n=1 := by omega
      simp [binaryTail,he,evalBits]
    · have hd : n/2<n := Nat.div_lt_self hn (by decide)
      have hp : 0<n/2 := by omega
      have hval := ih (n/2) hd hp
      rw [binaryTail,ite_eq_right hs,evalBits_append,hval]
      have hm : n%2=0 ∨ n%2=1 := by omega
      rcases hm with hm|hm <;> simp [evalBits,bitValue,hm] <;> omega

def encodeNat (n : Nat) : Word :=
  let payload := binaryTail (n+1)
  List.replicate payload.length false ++ true::payload

theorem encodeNat_code (n : Nat) : NatCode n (encodeNat n) :=
  ⟨binaryTail (n+1),rfl,(binaryTail_value (n+1) (by omega)).symm⟩

theorem encodeNat_syntax (n : Nat) (tail : Word) :
    NatSyntax n (encodeNat n++tail) tail := ⟨encodeNat n,encodeNat_code n,rfl⟩

def encodeLiteral (l : Literal) : Word := (!l.positive)::encodeNat l.var

def encodeClause (c : Clause) : Word := encodeNat c.length ++ c.flatMap encodeLiteral

def encode (s : Source) : Word := magic ++ List.replicate s.variables true ++
  false::(encodeNat s.clauses.length ++ s.clauses.flatMap encodeClause)

theorem encodeLiteral_syntax (n : Nat) (l : Literal) (tail : Word) (hl : l.var<n) :
    LiteralSyntax n l (encodeLiteral l++tail) tail :=
  ⟨encodeNat l.var++tail,rfl,encodeNat_syntax l.var tail,hl⟩

theorem literal_sequence_encode (n : Nat) (c : Clause) (tail : Word)
    (hc : CountingCNF.ClauseBelow n c) :
    SequenceSyntax (LiteralSyntax n) c (c.flatMap encodeLiteral++tail) tail := by
  induction c with
  | nil => exact SequenceSyntax.nil _
  | cons l ls ih =>
    have hl := hc l (by simp)
    have ht : CountingCNF.ClauseBelow n ls := fun a ha => hc a (by simp [ha])
    have hhead := encodeLiteral_syntax n l (ls.flatMap encodeLiteral++tail) hl
    simpa [List.flatMap_cons,List.append_assoc] using SequenceSyntax.cons hhead (ih ht)

theorem encodeClause_syntax (n : Nat) (c : Clause) (tail : Word)
    (hc : CountingCNF.ClauseBelow n c) : ClauseSyntax n c (encodeClause c++tail) tail := by
  refine ⟨c.flatMap encodeLiteral++tail,?_,literal_sequence_encode n c tail hc⟩
  simpa [encodeClause,List.append_assoc] using encodeNat_syntax c.length (c.flatMap encodeLiteral++tail)

theorem clause_sequence_encode (n : Nat) (f : CNF) (tail : Word)
    (hc : Covers (List.range n) f) :
    SequenceSyntax (ClauseSyntax n) f (f.flatMap encodeClause++tail) tail := by
  induction f with
  | nil => exact SequenceSyntax.nil _
  | cons c cs ih =>
    have hhead : CountingCNF.ClauseBelow n c := by
      intro l hl
      exact List.mem_range.mp (hc c (by simp) l hl)
    have ht : Covers (List.range n) cs := fun d hd l hl => hc d (by simp [hd]) l hl
    have hs := encodeClause_syntax n c (cs.flatMap encodeClause++tail) hhead
    simpa [List.flatMap_cons,List.append_assoc] using SequenceSyntax.cons hs (ih ht)

/-- Every bounded declared formula has the literal CNS word, with no trailing bits. -/
theorem encode_syntax (s : Source) (hc : Covers (List.range s.variables) s.clauses) :
    CNSSyntax s (encode s) := by
  let tail := encodeNat s.clauses.length ++ s.clauses.flatMap encodeClause
  refine ⟨List.replicate s.variables true ++ false::tail,tail,
    s.clauses.flatMap encodeClause,?_,rfl,encodeNat_syntax _ _,?_⟩
  · simp [encode,tail,List.append_assoc]
  · simpa using clause_sequence_encode s.variables s.clauses [] hc

/-- Exact parse/serialize identity for the actual source grammar. -/
theorem parse_encode (s : Source) (hc : Covers (List.range s.variables) s.clauses) :
    parse (encode s)=some s := (parse_iff_syntax _ _).mpr (encode_syntax s hc)

/-- The compiled scalar output is the original compiler, on every encoded CNF. -/
theorem compile_encode (s : Source) (hc : Covers (List.range s.variables) s.clauses) :
    compile (encode s)=some (compileSource s) := by simp [compile,parse_encode s hc]

/-- The binary source counts all and only the declared finite assignments. -/
theorem count_encode (s : Source) (hc : Covers (List.range s.variables) s.clauses) :
    count (encode s)=MachineCounting.satCount s.variables s.clauses := by
  simp [count,parse_encode s hc,MachineCounting.satCount]

end ConvexUnfolding.BinarySource
