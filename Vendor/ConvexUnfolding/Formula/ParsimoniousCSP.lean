module

public import Complexity.CSPSAT
public import ConvexUnfolding.Formula.CountingBijection
import Lean.Elab.Tactic.Omega

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

The unchanged registered one-hot compiler has exactly one Boolean assignment
per finite-domain valuation. Boolean variables outside the actual rectangular
array are fixed to false, as in the existing declared-variable counting source.
This module adds inverse proofs to the registered compiler; it does not change
the compiler, its semantics, or the source assignment convention.
-/

@[expose] public section

namespace ConvexUnfolding.MachineCounting

open Complexity Complexity.CSPSAT Complexity.SAT
open ConvexUnfolding.CountingSource

def bijectionTrans {α β γ : Type} (ab : SolutionBijection α β)
    (bc : SolutionBijection β γ) : SolutionBijection α γ where
  forward a := bc.forward (ab.forward a)
  backward c := ab.backward (bc.backward c)
  backward_forward a := by rw [bc.backward_forward, ab.backward_forward]
  forward_backward c := by rw [ab.forward_backward, bc.forward_backward]

def bijectionSymm {α β : Type} (ab : SolutionBijection α β) : SolutionBijection β α where
  forward := ab.backward
  backward := ab.forward
  backward_forward := ab.forward_backward
  forward_backward := ab.backward_forward

theorem atomIndex_surjective {m d n : Nat} (hn : n < m * (d + 1)) :
    ∃ atom : Atom m d, atomIndex atom = n := by
  have hi : n / (d + 1) < m :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < d + 1)).mpr hn
  refine ⟨(⟨n / (d + 1), hi⟩, ⟨n % (d + 1), Nat.mod_lt _ (by omega)⟩), ?_⟩
  simpa only [atomIndex, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div n (d + 1)

theorem assignmentOf_outside {m d : Nat} (v : Valuation m d) (i : Nat)
    (hi : m * (d + 1) ≤ i) : assignmentOf v i = false := by
  cases h : assignmentOf v i with
  | false => rfl
  | true =>
    obtain ⟨j, _, hj⟩ := List.any_eq_true.mp h
    have heq : atomIndex (j, v j) = i := of_decide_eq_true hj
    have hlt := atomIndex_lt (j, v j)
    omega

theorem assignmentOf_injective {m d : Nat} {v w : Valuation m d}
    (h : assignmentOf v = assignmentOf w) : v = w := by
  funext i
  have hv : assignmentOf v (atomIndex (i, v i)) = true :=
    (assignmentOf_atom v (i, v i)).mpr rfl
  rw [h] at hv
  exact ((assignmentOf_atom w (i, v i)).mp hv).symm

theorem assignmentOf_valuationOf {m d : Nat} (a : Assignment)
    (hrows : ∀ i : Fin m, Complexity.Constraints.countTrue a (rowVariables d i) = 1)
    (hout : ∀ i, m * (d + 1) ≤ i → a i = false) :
    assignmentOf (valuationOf a hrows) = a := by
  funext i
  by_cases hi : i < m * (d + 1)
  · obtain ⟨atom, rfl⟩ := atomIndex_surjective hi
    apply Bool.eq_iff_iff.mpr
    exact (assignmentOf_atom _ atom).trans (valuationOf_atom a hrows atom).symm
  · rw [assignmentOf_outside _ _ (by omega), hout _ (by omega)]

theorem valuationOf_satisfies {m d : Nat} (problem : Instance m d)
    (a : Assignment) (ha : evalCNF a (CSPSAT.encode problem) = true) :
    Satisfied (valuationOf a ((encode_correct a problem).mp ha).1) problem := by
  intro tuple ht
  obtain ⟨atom, ha', hf⟩ := ((encode_correct a problem).mp ha).2 tuple ht
  refine ⟨atom, ha', ?_⟩
  intro heq
  have := (valuationOf_atom a ((encode_correct a problem).mp ha).1 atom).mpr heq
  simp [hf] at this

/-- Exactly one finite Boolean assignment for each satisfying finite-domain
valuation of the actual registered `CSPSAT.encode` output. -/
noncomputable def csp_bijection {m d : Nat} (problem : Instance m d) :
    SolutionBijection {v : Valuation m d // Satisfied v problem}
      (FiniteSatSolution (m * (d + 1)) (CSPSAT.encode problem)) where
  forward v := ⟨assignmentOf v.val, assignmentOf_outside v.val,
    valuation_satisfies_encode v.val problem v.property⟩
  backward a := ⟨valuationOf a.val ((encode_correct a.val problem).mp a.property.2).1,
    valuationOf_satisfies problem a.val a.property.2⟩
  backward_forward v := by
    apply Subtype.ext
    apply assignmentOf_injective
    exact assignmentOf_valuationOf (assignmentOf v.val) (assignmentOf_oneHot v.val)
      (assignmentOf_outside v.val)
  forward_backward a := by
    apply Subtype.ext
    exact assignmentOf_valuationOf a.val
      ((encode_correct a.val problem).mp a.property.2).1 a.property.1

/-- Pointwise CNF equivalence preserves finite assignments literally. -/
def equivalent_bijection (n : Nat) (f g : CNF)
    (h : ∀ a, evalCNF a f = true ↔ evalCNF a g = true) :
    SolutionBijection (FiniteSatSolution n f) (FiniteSatSolution n g) where
  forward a := ⟨a.val, a.property.1, (h a.val).mp a.property.2⟩
  backward a := ⟨a.val, a.property.1, (h a.val).mpr a.property.2⟩
  backward_forward _ := Subtype.ext rfl
  forward_backward _ := Subtype.ext rfl

end ConvexUnfolding.MachineCounting
