module

public import ConvexUnfolding.Machines.RationalCanonicality
public import ConvexUnfolding.Machines.Arithmetic.RegisteredBinaryGCD

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Concrete total CUN rational parser through actual binary gamma decoding,
denominator increment, gcd and sign checks. The stack theorem retains the
whole parsed record in registers; the registered single-tape endpoint proves
exact parser success and suffix output with a polynomial clock. A separate
tagged multi-field output serializer is not asserted here.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryRational

open Complexity Complexity.StackProgram BinaryArithmetic

def program := seq readFields canonicality
def programEncoding := readFieldsEncoding.sum canonicalityEncoding
def bound (L : Nat) := fieldsBound L+canonicalityBound L

def ParseResult (result : Option (Code × Word)) (decision : Bool) (out : Store) : Prop :=
  match result with
  | none => decision=false
  | some (q,tail) => decision=true ∧ SameFields q tail out

/-- All-word execution of the literal CUN rational parser, with a proved
instruction bound and the exact complete record/suffix on success. -/
theorem program_runs (bits : Word) :
    ∃t decision out, t≤bound bits.length ∧
      Exec program program.start (initial bits) t (decision,out) ∧
      ParseResult (parse bits) decision out := by
  obtain ⟨t,decision,r,ht,he,hr⟩ := readFields_runs bits
  cases hp : rawParse bits with
  | none =>
    have hh : decision=false := by simpa [FieldsResult,hp] using hr
    subst decision
    exact ⟨t,false,r,by unfold bound; omega,
      exec_seq_failure readFields canonicality he,by simp [ParseResult,parse,hp]⟩
  | some pair =>
    rcases pair with ⟨q,tail⟩
    have hh : decision=true ∧ r=fields q tail := by simpa [FieldsResult,hp] using hr
    rcases hh with ⟨rfl,rfl⟩
    have hsem := rawParse_some bits q tail hp
    obtain ⟨s,out,hs,hcheck,hfields⟩ := canonicality_runs bits.length q tail hsem.1 (by omega)
    refine ⟨t+s,decide q.numeric.Canonical,out,by unfold bound; omega,
      exec_seq readFields canonicality he hcheck,?_⟩
    by_cases hc : q.numeric.Canonical
    · simpa [ParseResult,parse,hp,hc] using hfields
    · simp [ParseResult,parse,hp,hc]

theorem bound_polynomial : PolynomialBound bound := by
  have hfield : PolynomialBound fieldsBound :=
    ((PolynomialBound.constant 28).mul PolynomialBound.identity).add (PolynomialBound.constant 59)
  have hshift : PolynomialBound (fun L => L+2) :=
    PolynomialBound.identity.add (PolynomialBound.constant 2)
  have hcanonical : PolynomialBound canonicalityBound :=
    ((gcdBound_polynomial.comp hshift).add
      ((PolynomialBound.constant 15).mul PolynomialBound.identity)).add (PolynomialBound.constant 49)
  exact hfield.add hcanonical

def stack : StackMachine.Machine := StackProgram.compile program programEncoding
def machine : Machine := StackCompile.compile stack
def registeredBudget (L : Nat) := StackCompile.budget stack L (bound L)

theorem stack_runs (bits : Word) :
    ∃t decision out, t≤bound bits.length ∧
      StackMachine.runInput stack t bits=some (decision,out) ∧
      ParseResult (parse bits) decision out := by
  obtain ⟨t,decision,out,ht,he,hr⟩ := program_runs bits
  exact ⟨t,decision,out,ht,compile_exec programEncoding he,hr⟩

theorem machine_polynomialTime : PolynomialTimeMachine machine := by
  apply StackCompile.polynomialTimeMachine_of_stack stack bound bound_polynomial
  intro bits
  obtain ⟨t,decision,out,ht,he,_⟩ := stack_runs bits
  exact ⟨t,decision,out,ht,he⟩

/-- The actual physical machine halts on every word. Its decision is
exactly the original CUN `parseRat` success bit, and successful physical
output is the original unconsumed suffix. The full parsed fields remain
available in the stronger stack-register theorem above. -/
theorem machine_runs (bits : Word) :
    ∃t decision tape, t≤registeredBudget bits.length ∧
      runInput machine t bits=some (decision,tape) ∧
      decision=(BinaryTarget.parseRat bits).isSome ∧
      (∀q tail, BinaryTarget.parseRat bits=some (q,tail) → tape.output=tail) := by
  obtain ⟨t,decision,out,ht,he,hr⟩ := stack_runs bits
  obtain ⟨s,tape,hs,hphysical,houtput⟩ := StackCompile.simulate stack t bits (decision,out) he
  refine ⟨s,decision,tape,Nat.le_trans hs (StackCompile.budget_mono stack bits.length ht),hphysical,?_,?_⟩
  · cases hp : parse bits with
    | none =>
      have hd : decision=false := by simpa [ParseResult,hp] using hr
      have hnone := (parse_none_iff bits).mp hp
      simp [hd,hnone]
    | some pair =>
      rcases pair with ⟨q,tail⟩
      have hd : decision=true := (show decision=true ∧ SameFields q tail out by
        simpa [ParseResult,hp] using hr).1
      have hsome := (parse_some bits q tail hp).1
      simp [hd,hsome]
  · intro q tail hq
    cases hp : parse bits with
    | none =>
      have hnone := (parse_none_iff bits).mp hp
      rw [hnone] at hq
      contradiction
    | some pair =>
      rcases pair with ⟨c,last⟩
      have hh : decision=true ∧ SameFields c last out := by simpa [ParseResult,hp] using hr
      have hsome := (parse_some bits c last hp).1
      rw [hq] at hsome
      have hlast : tail=last := congrArg Prod.snd (Option.some.inj hsome)
      rw [hlast,houtput]
      exact hh.2.1

end ConvexUnfolding.TargetRuntime.BinaryRational
