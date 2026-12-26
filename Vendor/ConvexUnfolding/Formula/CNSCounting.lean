module

public import ConvexUnfolding.Formula.CNSParser
public import ConvexUnfolding.Util.FiniteCounting

/-!
# Exact binary source counting through the literal separated-weight compiler

Copyright (c) 2026 Robert D. Barish.
Apache-2.0. This composes the actual total CNS-v1 parser with the unchanged
CountingCNF/balanced/simple-triple construction. Invalid words count zero.
All satisfying declared assignments, including unused variables, are counted.
No geometric multiplicity, normalizer or machine runtime is assumed here.
-/

@[expose] public section
namespace ConvexUnfolding.BinarySource

open Complexity.SAT ConvexUnfolding.CountingSource ConvexUnfolding.CountingBridge
  ConvexUnfolding.MachineCounting ConvexUnfolding.CountingSimplePadding
  ConvexUnfolding.CountingCNF ConvexUnfolding.SATEncoding

structure Compiled where
  weights : List Nat
  target : Nat
  triples : Nat
deriving DecidableEq, Repr

def compileSource (s : Source) : Compiled :=
  ⟨separatedWeights s.variables s.clauses,separatedTarget s.variables s.clauses,
    (balancedWeights s.variables s.clauses).length⟩

def compile (bits : Word) : Option Compiled := (parse bits).map compileSource

def count (bits : Word) : Nat :=
  match parse bits with
  | none => 0
  | some s => countWords s.variables (satWordCheck s.clauses)

def subsetCheck (c : Compiled) (w : Word) : Bool := decide (SATWeights.choose c.weights w=c.target)

def compiledCount (bits : Word) : Nat :=
  match compile bits with
  | none => 0
  | some c => countWords c.weights.length (subsetCheck c)

/-- The literal fixed-length SAT words and final indexed subsets have explicit
inverse maps; no cardinality or multiplicity premise is used. -/
theorem source_word_subset_bijection (bits : Word) (s : Source) (h : parse bits=some s) :
    Nonempty (SolutionBijection
      {w : Word // w.length=s.variables ∧ satWordCheck s.clauses w=true}
      (IndexedSubsetSolution (compileSource s).weights (compileSource s).target)) := by
  obtain ⟨b⟩ := full_cnf_separated_bijection s.variables s.clauses (parse_covers bits s h)
  exact ⟨(sat_word_bijection s.variables s.clauses).comp b⟩

def subset_check_bijection (c : Compiled) : SolutionBijection
    (IndexedSubsetSolution c.weights c.target)
    {w : Word // w.length=c.weights.length ∧ subsetCheck c w=true} where
  forward w := ⟨w.val,w.property.1,by simpa [subsetCheck] using w.property.2⟩
  backward w := ⟨w.val,w.property.1,by simpa [subsetCheck] using w.property.2⟩
  backward_forward _ := Subtype.ext rfl
  forward_backward _ := Subtype.ext rfl

/-- An exact equality of executable finite counts for every binary source word.
Both sides are zero on malformed words. -/
theorem count_eq_compiledCount (bits : Word) : count bits=compiledCount bits := by
  cases hp : parse bits with
  | none => simp [count,compiledCount,compile,hp]
  | some s =>
    obtain ⟨b⟩ := source_word_subset_bijection bits s hp
    have h := countWords_bijection s.variables (compileSource s).weights.length
      (satWordCheck s.clauses) (subsetCheck (compileSource s))
      (b.comp (subset_check_bijection (compileSource s)))
    simpa [count,compiledCount,compile,hp] using h

/-- Actual successful compilation emits exactly three positive sources per
old balanced weight, with total weight three times its positive target. -/
theorem compiled_contract (bits : Word) (c : Compiled) (h : compile bits=some c) :
    5≤c.triples ∧ c.weights.length=3*c.triples ∧
    (∀w∈c.weights,0<w) ∧ c.weights.sum=3*c.target ∧
    0<c.target ∧ c.target<4^c.weights.length := by
  cases hp : parse bits with
  | none => simp [compile,hp] at h
  | some s =>
    have he : compileSource s=c := by simpa [compile,hp] using h
    subst c
    obtain ⟨_,hpos,hsum,ht,hbound⟩ := separated_contract s.variables s.clauses
      (parse_covers bits s hp)
    refine ⟨?_,?_,hpos,hsum,ht,hbound⟩
    · change 5≤(balancedWeights s.variables s.clauses).length
      rw [balancedWeights_length]
      omega
    · exact paddedWeights_length _ _

/-- The actual binary input length bounds the number of owner doublets linearly. -/
theorem compiled_triple_bound (bits : Word) (c : Compiled) (h : compile bits=some c) :
    c.triples≤4*bits.length ∧ c.weights.length≤12*bits.length := by
  cases hp : parse bits with
  | none => simp [compile,hp] at h
  | some s =>
    have he : compileSource s=c := by simpa [compile,hp] using h
    subst c
    have hb := parse_size_bound bits s hp
    have ha := auxiliaryCount_le_literals s.clauses
    have hr : (compileSource s).triples=2*(s.variables+s.clauses.length+
        4*auxiliaryCount s.clauses+2)+1 := balancedWeights_length s.variables s.clauses
    have hn := (compiled_contract bits (compileSource s) (by simp [compile,hp])).2.1
    omega

/-- Malformed source strings cannot acquire assignments or subset witnesses. -/
theorem malformed_zero (bits : Word) (h : parse bits=none) :
    count bits=0 ∧ compile bits=none ∧ compiledCount bits=0 := by
  simp [count,compile,compiledCount,h]

end ConvexUnfolding.BinarySource
