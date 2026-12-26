module

public import ConvexUnfolding.Nets.Guards.CnfGenBase

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Frozen CNF = generator output, pieces

Generated.
Kernel checks (`decide +kernel` on `pieceOK`): for each piece, the frozen clauses of that
range, renamed by the frozen variable table, are exactly the generator's clauses.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.H1Cert
open ConvexUnfolding.SectionI.Fib.Rup

theorem piece_z27 : pieceOK 27557 511 (genZ 27) = true := by decide +kernel

theorem piece_z28 : pieceOK 28068 436 (genZ 28) = true := by decide +kernel

theorem piece_z29 : pieceOK 28504 659 (genZ 29) = true := by decide +kernel

theorem piece_z30 : pieceOK 29163 511 (genZ 30) = true := by decide +kernel

theorem piece_z31 : pieceOK 29674 436 (genZ 31) = true := by decide +kernel

theorem piece_z32 : pieceOK 30110 731 (genZ 32) = true := by decide +kernel

theorem piece_z33 : pieceOK 30841 583 (genZ 33) = true := by decide +kernel

theorem piece_z34 : pieceOK 31424 436 (genZ 34) = true := by decide +kernel

theorem piece_z35 : pieceOK 31860 731 (genZ 35) = true := by decide +kernel

theorem piece_z36 : pieceOK 32591 583 (genZ 36) = true := by decide +kernel

theorem piece_z37 : pieceOK 33174 436 (genZ 37) = true := by decide +kernel

theorem piece_z38 : pieceOK 33610 659 (genZ 38) = true := by decide +kernel

end ConvexUnfolding.SectionI.H1Cert
