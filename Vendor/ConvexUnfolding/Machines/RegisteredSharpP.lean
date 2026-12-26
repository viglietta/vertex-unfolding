module

public import ConvexUnfolding.Machines.CountedGuesser
import Lean.Elab.Tactic.Omega

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Counting polynomial time on the actual registered binary nondeterministic
single-tape model. An accepting path is a leaf of the finite tree of distinct
instructions, not a raw padded choice list. All paths halt within the same
polynomial clock. The equivalence with polynomial-time verifier counting is
proved by the concrete trace verifier and unique-code guesser, with their
actual compiled runtime bounds.
-/

@[expose] public section

namespace ConvexUnfolding.MachineCounting

open Complexity Complexity.NTM
open ConvexUnfolding.CountingBridge ConvexUnfolding.CountingSource

/-- The polynomial path-totality condition is exactly the one used by the
registered `NondeterministicPolyTime` definition. -/
def NMachineClock (M : NMachine) (c k : Nat) : Prop :=
  ∀ input choices : Word, choices.length = powerBound c k input.length →
    M.run choices M.start (Tape.ofInput input) ≠ none

/-- #P on the registered machine model: polynomially clocked total machines
with one count per accepting instruction path. -/
def InSharpP (f : Word → Nat) : Prop :=
  ∃ M : NMachine, ∃ c k, NMachineClock M c k ∧
    ∀ input, f input = pathCount M (powerBound c k input.length) M.start (Tape.ofInput input)

/-- The standard bounded-certificate counting presentation, using the actual
registered polynomial-time deterministic verifier and pair serialization. -/
def InVerifierSharpP (f : Word → Nat) : Prop :=
  ∃ V : Machine, ∃ c k, ∃ check : Word → Word → Bool,
    PolynomialTimeMachine V ∧
    (∀ x w, Accepts V (pairWords x w) ↔ check x w = true) ∧
    ∀ x, f x = countBounded (powerBound c k x.length) (check x)

theorem inVerifierSharpP_of_inSharpP {f : Word → Nat} (hf : InSharpP f) :
    InVerifierSharpP f := by
  obtain ⟨M, c, k, _, hcount⟩ := hf
  refine ⟨traceVerifierMachine M, c, k,
    (fun x w => traceAccept M w M.start (Tape.ofInput x)),
    (traceVerifierMachine_spec M).1, (traceVerifierMachine_spec M).2, ?_⟩
  intro x
  rw [countBounded_traceAccept]
  exact hcount x

theorem inSharpP_of_inVerifierSharpP {f : Word → Nat} (hf : InVerifierSharpP f) :
    InSharpP f := by
  obtain ⟨V, c, k, check, ⟨cV, kV, hV⟩, hcheck, hcount⟩ := hf
  obtain ⟨rc, rk, hbound⟩ := canonicalGuesserBound_polynomial V c k cV kV
  refine ⟨canonicalGuesser V c k, rc, rk, ?_, ?_⟩
  · intro x choices hlen
    exact (canonicalGuesser_spec V c k cV kV hV x).1 choices
      (by rw [hlen]; exact hbound x.length)
  · intro x
    rw [canonicalGuesser_count V c k cV kV hV check hcheck x _ (hbound x.length)]
    exact hcount x

/-- The two counting presentations coincide by actual polynomial-time machine
constructions, including their certificate and accepting-path multiplicities. -/
theorem inSharpP_iff_verifier {f : Word → Nat} : InSharpP f ↔ InVerifierSharpP f :=
  ⟨inVerifierSharpP_of_inSharpP, inSharpP_of_inVerifierSharpP⟩

theorem countBounded_eq_countWords_of_length (bound : Nat) (check : Word → Bool)
    (hshape : ∀ w, check w = true → w.length = bound) :
    countBounded bound check = countWords bound check := by
  apply countBounded_countWords_bijection
  exact {
    forward := fun w => ⟨w.val, hshape w.val w.property.2, w.property.2⟩
    backward := fun w => ⟨w.val, Nat.le_of_eq w.property.1, w.property.2⟩
    backward_forward := fun _ => Subtype.ext rfl
    forward_backward := fun _ => Subtype.ext rfl }

/-- Fixed-length witnesses, including a unique zero-padded mask convention,
give a real #P machine whenever their actual total verifier is supplied. The
length premise is a property of the verifier's accepted language. -/
theorem fixedWitness_sharpP (V : Machine) (c k : Nat) (check : Word → Word → Bool)
    (hV : PolynomialTimeMachine V)
    (hcheck : ∀ x w, Accepts V (pairWords x w) ↔ check x w = true)
    (hshape : ∀ x w, check x w = true → w.length = powerBound c k x.length) :
    InSharpP (fun x => countWords (powerBound c k x.length) (check x)) := by
  apply inSharpP_of_inVerifierSharpP
  refine ⟨V, c, k, check, hV, hcheck, ?_⟩
  intro x
  exact (countBounded_eq_countWords_of_length _ (check x) (hshape x)).symm

/-- Counting Cook--Levin for every function in the actual registered #P class.
The emitter is genuinely `PolyTime`; exact equality includes all tableau and
one-hot variables and every accepting machine path. The separate conversion
from foundation SAT words to CNS-v1 remains an explicit encoding obligation. -/
theorem sharpP_cookLevin {f : Word → Nat} (hf : InSharpP f) :
    ∃ V : Machine, ∃ wc wk rc rk,
      PolyTime (CookLevinEmitter.verifierWord V wc wk rc rk) ∧
      PolynomialBound (verifierVariables V wc wk rc rk) ∧
      ∀ x, f x = satCount (verifierVariables V wc wk rc rk x.length)
        (emittedCNF V wc wk rc rk x) := by
  obtain ⟨M, wc, wk, _, hcount⟩ := hf
  obtain ⟨rc, rk, hp, hv, he⟩ := registered_pathCount_cookLevin M wc wk
  exact ⟨traceVerifierMachine M, wc, wk, rc, rk, hp, hv,
    fun x => (hcount x).trans (he x).symm⟩

/-- The usual many-one counting reduction, with literal equality of counts
and an actual registered polynomial-time word transducer. -/
def ParsimoniousPolyReduction (f g : Word → Nat) : Prop :=
  ∃ r : Word → Word, PolyTime r ∧ ∀ x, f x = g (r x)

def SharpPHard (g : Word → Nat) : Prop :=
  ∀ f : Word → Nat, InSharpP f → ParsimoniousPolyReduction f g

def SharpPComplete (g : Word → Nat) : Prop := InSharpP g ∧ SharpPHard g

end ConvexUnfolding.MachineCounting
