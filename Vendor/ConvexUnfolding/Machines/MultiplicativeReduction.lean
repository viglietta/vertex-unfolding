module

public import ConvexUnfolding.Machines.Arithmetic.RegisteredFactorPair
public import ConvexUnfolding.Machines.RegisteredSharpP

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Explicit counting-reduction conventions for an input-dependent positive
multiplicative factor. The registered quotient postprocessor is proved;
this module does not assert the missing geometric constructor, factor
program, global fiber identity or target counting membership.
-/

@[expose] public section
namespace ConvexUnfolding.MachineCounting

open Complexity TargetRuntime.BinaryArithmetic

/-- One oracle query with registered polynomial-time instance and output
transformations. Counts are unsigned little-endian binary words. Recovery
receives the original instance and the oracle answer in `pairWords` format;
it works for every binary representation of that answer and returns a
canonical binary representation of the source count. Runtime is polynomial
in the combined instance/answer length, as in a binary metric reduction. -/
def BinaryMetricPolyReduction (f g : Word → Nat) : Prop :=
  ∃query recover : Word → Word,
    PolyTime query ∧ PolyTime recover ∧
    ∀x answer, value answer=g (query x) →
      Canonical (recover (pairWords x answer)) ∧
      value (recover (pairWords x answer))=f x

/-- A positive multiplicative reduction requires actual registered programs
for both the target instance and the binary factor, with an all-input
positive factor and exact count equation. No satisfiability decision is
allowed as an implicit method for producing the factor. -/
def MultiplicativePolyReduction (f g : Word → Nat) : Prop :=
  ∃query factor : Word → Word,
    PolyTime query ∧ PolyTime factor ∧
    (∀x,0<value (factor x)) ∧
    ∀x,g (query x)=value (factor x)*f x

/-- Exact factor recovery on paired original-instance/oracle-answer input. -/
def recoverWord (factor : Word → Word) (w : Word) : Word :=
  quotientWord (FactorPair.wordFunction factor w)

theorem recoverWord_polyTime (factor : Word → Word) (hf : PolyTime factor) :
    PolyTime (recoverWord factor) := by
  unfold recoverWord
  exact polyTime_comp (f:=FactorPair.wordFunction factor) (g:=quotientWord)
    quotientWord_polyTime (FactorPair.wordFunction_polyTime factor hf)

@[simp] theorem recoverWord_pair (factor : Word → Word) (x answer : Word) :
    recoverWord factor (pairWords x answer)=quotient answer (factor x) := by
  simp [recoverWord]

theorem recoverWord_canonical (factor : Word → Word) (w : Word) :
    Canonical (recoverWord factor w) := quotientWord_canonical _

theorem recoverWord_exact (factor : Word → Word) (x answer : Word) (n : Nat)
    (hpositive : 0<value (factor x)) (hcount : value answer=value (factor x)*n) :
    value (recoverWord factor (pairWords x answer))=n := by
  change value (quotientWord (FactorPair.wordFunction factor (pairWords x answer)))=n
  rw [FactorPair.wordFunction_pair]
  exact quotientWord_exact_factor answer (factor x) n hpositive hcount

/-- The supplied positive-factor convention entails an ordinary binary
metric reduction, using the concrete registered quotient transducer. -/
theorem MultiplicativePolyReduction.to_binaryMetric {f g : Word → Nat}
    (h : MultiplicativePolyReduction f g) : BinaryMetricPolyReduction f g := by
  obtain ⟨query,factor,hquery,hfactor,hpositive,hcount⟩ := h
  refine ⟨query,recoverWord factor,hquery,recoverWord_polyTime factor hfactor,?_⟩
  intro x answer ha
  exact ⟨recoverWord_canonical factor _,recoverWord_exact factor x answer (f x)
    (hpositive x) (ha.trans (hcount x))⟩

/-- Positive factors preserve zero and positive counts, hence the associated
language many-one reduction. This includes unsatisfiable source inputs. -/
theorem MultiplicativePolyReduction.to_positiveLanguage {f g : Word → Nat}
    (h : MultiplicativePolyReduction f g) :
    PolyRed (fun x => 0<f x) (fun x => 0<g x) := by
  obtain ⟨query,factor,hquery,_,hpositive,hcount⟩ := h
  refine ⟨query,hquery,?_⟩
  intro x
  change 0<f x ↔ 0<g (query x)
  rw [hcount x]
  constructor
  · intro hf
    exact Nat.mul_pos (hpositive x) hf
  · intro hg
    by_cases hz : f x=0
    · simp [hz] at hg
    · omega

/-- Parsimonious source reductions may precede a multiplicative reduction;
the latter factor is composed with the actual source transducer. -/
theorem MultiplicativePolyReduction.precompose_parsimonious {f g h : Word → Nat}
    (hfg : ParsimoniousPolyReduction f g) (hgh : MultiplicativePolyReduction g h) :
    MultiplicativePolyReduction f h := by
  obtain ⟨source,hsource,hcounts⟩ := hfg
  obtain ⟨query,factor,hquery,hfactor,hpositive,hcount⟩ := hgh
  refine ⟨fun x => query (source x),fun x => factor (source x),
    polyTime_comp hquery hsource,polyTime_comp hfactor hsource,
    fun x => hpositive (source x),?_⟩
  intro x
  rw [hcount (source x),hcounts x]

/-- Counting hardness under the binary metric convention, explicitly
separate from the inherited parsimonious `SharpPHard` predicate. -/
def BinaryMetricSharpPHard (g : Word → Nat) : Prop :=
  ∀f : Word → Nat, InSharpP f → BinaryMetricPolyReduction f g

def BinaryMetricSharpPComplete (g : Word → Nat) : Prop :=
  InSharpP g ∧ BinaryMetricSharpPHard g

theorem binaryMetricSharpPHard_of_multiplicative {f g : Word → Nat}
    (hf : SharpPHard f) (hfg : MultiplicativePolyReduction f g) : BinaryMetricSharpPHard g := by
  intro h hh
  exact ((hfg.precompose_parsimonious (hf h hh))).to_binaryMetric

/-- The target's actual counting membership remains a separate premise. -/
theorem binaryMetricSharpPComplete_of_multiplicative {f g : Word → Nat}
    (hf : SharpPHard f) (hfg : MultiplicativePolyReduction f g) (hg : InSharpP g) :
    BinaryMetricSharpPComplete g :=
  ⟨hg,binaryMetricSharpPHard_of_multiplicative hf hfg⟩

end ConvexUnfolding.MachineCounting
