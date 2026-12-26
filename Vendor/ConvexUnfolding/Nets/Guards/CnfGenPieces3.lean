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

theorem piece_z39 : pieceOK 34269 511 (genZ 39) = true := by decide +kernel

theorem piece_z40 : pieceOK 34780 436 (genZ 40) = true := by decide +kernel

theorem piece_z41 : pieceOK 35216 731 (genZ 41) = true := by decide +kernel

theorem piece_z42 : pieceOK 35947 583 (genZ 42) = true := by decide +kernel

theorem piece_z43 : pieceOK 36530 436 (genZ 43) = true := by decide +kernel

theorem piece_z44 : pieceOK 36966 659 (genZ 44) = true := by decide +kernel

theorem piece_z45 : pieceOK 37625 511 (genZ 45) = true := by decide +kernel

theorem piece_z46 : pieceOK 38136 436 (genZ 46) = true := by decide +kernel

theorem piece_z47 : pieceOK 38572 729 (genZ 47) = true := by decide +kernel

theorem piece_z48 : pieceOK 39301 581 (genZ 48) = true := by decide +kernel

theorem piece_z49 : pieceOK 39882 434 (genZ 49) = true := by decide +kernel

theorem piece_z50 : pieceOK 40316 657 (genZ 50) = true := by decide +kernel

end ConvexUnfolding.SectionI.H1Cert
