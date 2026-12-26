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

theorem piece_z3 : pieceOK 0 2167 (genZ 3) = true := by decide +kernel

theorem piece_z4 : pieceOK 2167 1649 (genZ 4) = true := by decide +kernel

theorem piece_z5 : pieceOK 3816 806 (genZ 5) = true := by decide +kernel

theorem piece_z6 : pieceOK 4622 659 (genZ 6) = true := by decide +kernel

theorem piece_z7 : pieceOK 5281 2602 (genZ 7) = true := by decide +kernel

theorem piece_z8 : pieceOK 7883 1189 (genZ 8) = true := by decide +kernel

theorem piece_z9 : pieceOK 9072 659 (genZ 9) = true := by decide +kernel

theorem piece_z10 : pieceOK 9731 659 (genZ 10) = true := by decide +kernel

theorem piece_z11 : pieceOK 10390 3089 (genZ 11) = true := by decide +kernel

theorem piece_z12 : pieceOK 13479 736 (genZ 12) = true := by decide +kernel

theorem piece_z13 : pieceOK 14215 659 (genZ 13) = true := by decide +kernel

theorem piece_z14 : pieceOK 14874 1877 (genZ 14) = true := by decide +kernel

end ConvexUnfolding.SectionI.H1Cert
