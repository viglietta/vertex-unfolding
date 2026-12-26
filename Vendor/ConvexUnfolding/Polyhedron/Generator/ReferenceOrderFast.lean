module

public import ConvexUnfolding.Polyhedron.Generator.ReferenceOrderPredicates
public import ConvexUnfolding.Util.FastTable

/-!
Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0

# Indexed evaluation of the reference row checks

`rowValidF` is `rowValid` with the array lookups done through `FastTable.ag`, which the kernel
evaluates in a balanced tree; `rowValidF_eq` proves the two functions equal.
-/

@[expose] public section

namespace ConvexUnfolding.SectionC.ReferenceOrderChecks
open HistoryPlan CyclicHistory ReferenceOrderData FixedGuardData

def rowAtF (i : Nat) : Nat×Turn := (FastTable.ag rows i).getD (0,.stay)
def inverseAtF (i : Nat) : Nat := (FastTable.ag inverse i).getD 0
def terminalAtF (i : Nat) : Labels := (FastTable.ag terminalArray i).getD (0,0,0)
def referenceAtF (i : Nat) : Labels := (FastTable.ag referenceArray i).getD (0,0,0)

def rowValidF (i : Nat) : Bool := decide
  ((rowAtF i).1<1798 ∧ inverseAtF i<1798 ∧
   (rowAtF (inverseAtF i)).1=i ∧ inverseAtF (rowAtF i).1=i ∧
   referenceAtF i=rotateLabels (rowAtF i).2 (terminalAtF (rowAtF i).1))

theorem rowValidF_eq : rowValidF = rowValid := by
  have h1 : rowAtF = rowAt := by funext i; simp only [rowAtF, rowAt, FastTable.ag_array]
  have h2 : inverseAtF = inverseAt := by funext i; simp only [inverseAtF, inverseAt, FastTable.ag_array]
  have h3 : terminalAtF = terminalAt := by
    funext i; simp only [terminalAtF, terminalAt, FastTable.ag_array]
  have h4 : referenceAtF = referenceAt := by
    funext i; simp only [referenceAtF, referenceAt, FastTable.ag_array]
  funext i
  simp only [rowValidF, rowValid, h1, h2, h3, h4]

end ConvexUnfolding.SectionC.ReferenceOrderChecks
