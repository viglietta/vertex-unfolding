module

public import ConvexUnfolding.Nets.Guards.Chunk00
public import ConvexUnfolding.Nets.Guards.Chunk01
public import ConvexUnfolding.Nets.Guards.Chunk02
public import ConvexUnfolding.Nets.Guards.Chunk03
public import ConvexUnfolding.Nets.Guards.Chunk04
public import ConvexUnfolding.Nets.Guards.Chunk05
public import ConvexUnfolding.Nets.Guards.Chunk06
public import ConvexUnfolding.Nets.Guards.Chunk07
public import ConvexUnfolding.Nets.Guards.Chunk08
public import ConvexUnfolding.Nets.Guards.Chunk09
public import ConvexUnfolding.Nets.Guards.Chunk10
public import ConvexUnfolding.Nets.Guards.Chunk11
public import ConvexUnfolding.Nets.Guards.Chunk12
public import ConvexUnfolding.Nets.Guards.Chunk13
public import ConvexUnfolding.Nets.Guards.Chunk14
public import ConvexUnfolding.Nets.Guards.Chunk15
public import ConvexUnfolding.Nets.Guards.Chunk16

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The frozen guard CNF is unsatisfiable (assembly of the 17 chunk checks)

Proved here:
* `guard_cert_ranges : rangeR craw hraw 53094 22095 = true` (the chunk theorems chained with
  `Checker.rangeR_append`; no new kernel evaluation of the checker);
* `guard_empty : craw 75188 = 0` (the last lemma is the empty clause);
* `guard_cnf_unsat : ∀ a, ∃ i < numCnf, clauseSat a (guardCnf i) = false`: the frozen CNF
  `full_guard_netless.cnf`, held as Lean data
  `guardCnf i = clauseAt craw i`, has no satisfying assignment.

That `guardCnf` is the frozen DIMACS file (clause `i` = line `i+1`, literal codes `2v`, `2v+1`) is
checked by the reference program (also checks the file hash); that it is the
clause list of the stated rim-forest template generator is the kernel theorem of `ConvexUnfolding.Nets.Guards.CnfGen`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.H1Cert
open ConvexUnfolding.SectionI.Fib.Rup

theorem guard_cert_ranges : rangeR craw hraw 53094 22095 = true := by
  have h0 : rangeR craw hraw 53094 2811 = true := chunk00
  have h1 : rangeR craw hraw 53094 5174 = true :=
    rangeR_append craw hraw 2811 53094 2363 h0 chunk01
  have h2 : rangeR craw hraw 53094 7493 = true :=
    rangeR_append craw hraw 5174 53094 2319 h1 chunk02
  have h3 : rangeR craw hraw 53094 9601 = true :=
    rangeR_append craw hraw 7493 53094 2108 h2 chunk03
  have h4 : rangeR craw hraw 53094 10597 = true :=
    rangeR_append craw hraw 9601 53094 996 h3 chunk04
  have h5 : rangeR craw hraw 53094 13029 = true :=
    rangeR_append craw hraw 10597 53094 2432 h4 chunk05
  have h6 : rangeR craw hraw 53094 15234 = true :=
    rangeR_append craw hraw 13029 53094 2205 h5 chunk06
  have h7 : rangeR craw hraw 53094 16468 = true :=
    rangeR_append craw hraw 15234 53094 1234 h6 chunk07
  have h8 : rangeR craw hraw 53094 17036 = true :=
    rangeR_append craw hraw 16468 53094 568 h7 chunk08
  have h9 : rangeR craw hraw 53094 18102 = true :=
    rangeR_append craw hraw 17036 53094 1066 h8 chunk09
  have h10 : rangeR craw hraw 53094 18617 = true :=
    rangeR_append craw hraw 18102 53094 515 h9 chunk10
  have h11 : rangeR craw hraw 53094 19081 = true :=
    rangeR_append craw hraw 18617 53094 464 h10 chunk11
  have h12 : rangeR craw hraw 53094 19709 = true :=
    rangeR_append craw hraw 19081 53094 628 h11 chunk12
  have h13 : rangeR craw hraw 53094 20346 = true :=
    rangeR_append craw hraw 19709 53094 637 h12 chunk13
  have h14 : rangeR craw hraw 53094 20983 = true :=
    rangeR_append craw hraw 20346 53094 637 h13 chunk14
  have h15 : rangeR craw hraw 53094 21623 = true :=
    rangeR_append craw hraw 20983 53094 640 h14 chunk15
  have h16 : rangeR craw hraw 53094 22095 = true :=
    rangeR_append craw hraw 21623 53094 472 h15 chunk16
  exact h16

theorem guard_empty : craw 75188 = 0 := by decide +kernel

/-- **The frozen guard CNF is unsatisfiable.** -/
theorem guard_cnf_unsat (a : Nat → Bool) : ∃ i, i < numCnf ∧ clauseSat a (guardCnf i) = false :=
  unsat_of_range craw hraw 53094 22095 guard_cert_ranges (by decide) guard_empty a

end ConvexUnfolding.SectionI.H1Cert
