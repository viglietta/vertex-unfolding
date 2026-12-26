module

public import ConvexUnfolding.Machines.RationalFields
public import ConvexUnfolding.Machines.RationalGCD
public import ConvexUnfolding.Machines.RationalTests

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Actual canonical-rational check. The denominator is incremented in binary,
the concrete Euclid program computes gcd, and finite bit tests enforce gcd
one and the unchanged negative-zero rule. No numerical oracle is an opcode.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryRational

open Complexity Complexity.StackProgram Complexity.StackWords BinaryArithmetic
open Complexity.StackMachine (set)

def SameFields (q : Code) (tail : Word) (r : Store) : Prop :=
  r source=tail ∧ r signReg=[q.negative] ∧ r numerator=q.numerator ∧
    r denominatorMinusOne=q.denominatorMinusOne

theorem sameFields_fields (q : Code) (tail : Word) : SameFields q tail (fields q tail) := by
  simp [SameFields,fields,initial]

def denominatorStore (q : Code) (tail : Word) := set (fields q tail) denominator (denominatorWord q)

theorem denominatorStore_vacant (q : Code) (tail : Word) : GcdVacant (denominatorStore q tail) := by
  intro j hj
  have h0 : j≠0 := by intro h; subst j; omega
  have h1 : j≠1 := by intro h; subst j; omega
  have h2 : j≠2 := by intro h; subst j; omega
  have h3 : j≠3 := by intro h; subst j; omega
  have h4 : j≠4 := by intro h; subst j; omega
  simp [denominatorStore,fields,initial,StackMachine.set,h0,h1,h2,h3,h4]

theorem gcd_one_iff_canonical (q : Code) (hn : Canonical q.numerator)
    (hs : signAllowed q.negative q.numerator=true) :
    gcdWords q.numerator (denominatorWord q)=[true] ↔ q.numeric.Canonical := by
  rw [←canonical_one_iff _ (gcdWords_canonical _ _),gcdWords_value,denominatorWord_value]
  change Nat.gcd (value q.numerator) (value q.denominatorMinusOne+1)=1 ↔
    Nat.gcd (value q.numerator) (value q.denominatorMinusOne+1)=1 ∧
      (value q.numerator=0 → q.negative=false)
  exact ⟨fun h => ⟨h,(signAllowed_correct q.negative q.numerator hn).mp hs⟩,And.left⟩

def canonicality := seq signTest (seq increment (seq gcdCall oneTest))
def canonicalityEncoding := (Encoding.fin 3).sum
  (incrementEncoding.sum (gcdCallEncoding.sum (Encoding.fin 3)))
def canonicalityBound (L : Nat) := GCD.gcdBound (L+2)+15*L+49

/-- Exact canonicality decision with a proved cubic instruction bound.
The semantic original fields and suffix survive both decisions. -/
theorem canonicality_runs (L : Nat) (q : Code) (tail : Word)
    (hn : Canonical q.numerator)
    (hlen : q.numerator.length+q.denominatorMinusOne.length≤L) :
    ∃t out, t≤canonicalityBound L ∧
      Exec canonicality canonicality.start (fields q tail) t (decide q.numeric.Canonical,out) ∧
      SameFields q tail out := by
  obtain ⟨s,hs,hsgn⟩ := signTest_runs (fields q tail) q.negative q.numerator
    (by simp [fields]) (by simp [fields])
  cases ha : signAllowed q.negative q.numerator with
  | false =>
    have hnot : ¬q.numeric.Canonical := by
      intro hc
      have hh := (signAllowed_correct q.negative q.numerator hn).mpr hc.2
      rw [ha] at hh
      contradiction
    have hsgn' : Exec signTest signTest.start (fields q tail) s (false,fields q tail) := by
      simpa only [ha] using hsgn
    have he := exec_seq_failure signTest (seq increment (seq gcdCall oneTest)) hsgn'
    have he' : Exec canonicality canonicality.start (fields q tail) s (false,fields q tail) := he
    exact ⟨s,fields q tail,by unfold canonicalityBound; omega,
      by simpa [hnot] using he',sameFields_fields q tail⟩
  | true =>
    have hsgn' : Exec signTest signTest.start (fields q tail) s (true,fields q tail) := by
      simpa only [ha] using hsgn
    obtain ⟨t,ht,hinc⟩ := increment_runs (fields q tail)
      (by simp [fields,initial]) (by simp [fields,initial]) (by simp [fields,initial])
    have hinc' : Exec increment increment.start (fields q tail) t (true,denominatorStore q tail) := by
      simpa [denominatorStore,denominatorWord,fields] using hinc
    have ht' : t≤10*q.denominatorMinusOne.length+21 := by simpa [fields] using ht
    have hdenlen := denominatorWord_length q
    have hcap : ((denominatorStore q tail) numerator).length+
        ((denominatorStore q tail) denominator).length≤L+2 := by
      simp [denominatorStore,fields]
      omega
    obtain ⟨u,r,hu,hgcd,hvalue,hframe⟩ := gcdCall_runs (L+2) (denominatorStore q tail)
      (by simp [denominatorStore,fields,initial]) (denominatorStore_vacant q tail) hcap
    have hvalue' : r 7=gcdWords q.numerator (denominatorWord q) := by
      simpa [denominatorStore,fields] using hvalue
    obtain ⟨v,hv,htest⟩ := oneTest_runs r
    have heq : (r 7=[true])=q.numeric.Canonical :=
      propext (by rw [hvalue']; exact gcd_one_iff_canonical q hn ha)
    have hbool : decide (r 7=[true])=decide q.numeric.Canonical := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact Iff.of_eq heq
    rw [hbool] at htest
    have hall := exec_seq signTest _ hsgn'
      (exec_seq increment _ hinc' (exec_seq gcdCall oneTest hgcd htest))
    refine ⟨s+(t+(u+v)),set r (7:Fin 14) (r 7).tail,?_,hall,?_⟩
    · unfold canonicalityBound gcdCallBound at *
      omega
    · have h0 := hframe 0 (by decide)
      have h1 := hframe 1 (by decide)
      have h2 := hframe 2 (by decide)
      have h3 := hframe 3 (by decide)
      simpa [SameFields,denominatorStore,fields,initial] using And.intro h0 (And.intro h1 (And.intro h2 h3))

end ConvexUnfolding.TargetRuntime.BinaryRational
