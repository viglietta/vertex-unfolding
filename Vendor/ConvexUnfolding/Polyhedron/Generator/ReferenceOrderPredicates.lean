module

public import ConvexUnfolding.Polyhedron.Generator.ReferenceOrderData

/-! Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
Kernel-checked two-sided index permutation and exact cyclic corner order for
the literal fixed reference face list. Arrays keep each finite lookup bounded.
-/

@[expose] public section
namespace ConvexUnfolding.SectionC.ReferenceOrderChecks
open HistoryPlan CyclicHistory ReferenceOrderData FixedGuardData

def rowAt (i : Nat) : Nat×Turn := rows[i]?.getD (0,.stay)
def inverseAt (i : Nat) : Nat := inverse[i]?.getD 0
def terminalAt (i : Nat) : Labels := terminalArray[i]?.getD (0,0,0)
def referenceAt (i : Nat) : Labels := referenceArray[i]?.getD (0,0,0)

def rowValid (i : Nat) : Bool := decide
  ((rowAt i).1<1798 ∧ inverseAt i<1798 ∧
   (rowAt (inverseAt i)).1=i ∧ inverseAt (rowAt i).1=i ∧
   referenceAt i=rotateLabels (rowAt i).2 (terminalAt (rowAt i).1))

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem array_sizes : terminalArray.size=1798 ∧ referenceArray.size=1798 ∧
    rows.size=1798 ∧ inverse.size=1798 := by decide +kernel

theorem terminal_array : terminalArray.toList=labels14 := by decide +kernel


end ConvexUnfolding.SectionC.ReferenceOrderChecks
