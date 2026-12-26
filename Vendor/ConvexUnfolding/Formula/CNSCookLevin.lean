module

public import ConvexUnfolding.Machines.RegisteredSharpP
public import ConvexUnfolding.Formula.EmitterVariableCoverage
public import ConvexUnfolding.Machines.RegisteredSerializer
public import Complexity.Composition

/-!
# Parsimonious hardness of the literal CNS source count

Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

This composes the actual registered counting Cook--Levin emitter with the
actual total polynomial-time CNS serializer. Exact occurrence coverage of
the emitted rectangular variable array preserves all counted assignments.
This theorem is about the binary source count, not the geometric target.
-/

@[expose] public section
namespace ConvexUnfolding.BinarySource.CookLevin

open Complexity ConvexUnfolding.MachineCounting

def reduction (M : Machine) (wc wk rc rk : Nat) : Word → Word :=
  Serializer.unaryToCNS ∘ CookLevinEmitter.verifierWord M wc wk rc rk

theorem reduction_polyTime (M : Machine) (wc wk rc rk : Nat) :
    PolyTime (reduction M wc wk rc rk) :=
  Serializer.unaryToCNS_polyTime.comp (verifierWord_polyTime M wc wk rc rk)

theorem reduction_word (M : Machine) (wc wk rc rk : Nat) (input : Word) :
    reduction M wc wk rc rk input =
      encode ⟨verifierVariables M wc wk rc rk input.length,
        emittedCNF M wc wk rc rk input⟩ := by
  simp only [reduction, Function.comp_apply, Serializer.unaryToCNS,
    CookLevinEmitter.verifierWord, SAT.decode_encode]
  change encode ⟨SAT.variableBound (emittedCNF M wc wk rc rk input),
    emittedCNF M wc wk rc rk input⟩ = _
  rw [emitted_variableBound]

theorem count_reduction (M : Machine) (wc wk rc rk : Nat) (input : Word) :
    count (reduction M wc wk rc rk input) =
      satCount (verifierVariables M wc wk rc rk input.length)
        (emittedCNF M wc wk rc rk input) := by
  rw [reduction_word]
  apply count_encode
  intro c hc l hl
  apply List.mem_range.mpr
  have h := SAT.literal_lt_variableBound hc hl
  rw [emitted_variableBound] at h
  exact h

/-- Every polynomially clocked registered accepting-path count reduces with
literal equality to the actual total binary CNS count, by an actual registered
polynomial-time transducer. There is no assumed encoding or runtime field. -/
theorem cns_sharpPHard : SharpPHard count := by
  intro f hf
  obtain ⟨M,wc,wk,rc,rk,_,_,hcount⟩ := sharpP_cookLevin hf
  refine ⟨reduction M wc wk rc rk,reduction_polyTime M wc wk rc rk,?_⟩
  intro input
  rw [count_reduction]
  exact hcount input

/-- The actual binary source compiler preserves this hardness all the way to
the indexed positive balanced simple-triple subset count. This still makes no
claim about the subsequent geometric construction or its multiplicative fiber. -/
theorem compiled_source_sharpPHard : SharpPHard compiledCount := by
  intro f hf
  obtain ⟨r,hr,hcount⟩ := cns_sharpPHard f hf
  refine ⟨r,hr,?_⟩
  intro input
  exact (hcount input).trans (count_eq_compiledCount (r input))

end ConvexUnfolding.BinarySource.CookLevin
