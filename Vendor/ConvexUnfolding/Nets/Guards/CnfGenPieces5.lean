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

theorem piece_z63 : pieceOK 47753 583 (genZ 63) = true := by decide +kernel

theorem piece_z64 : pieceOK 48336 436 (genZ 64) = true := by decide +kernel

theorem piece_z65 : pieceOK 48772 731 (genZ 65) = true := by decide +kernel

theorem piece_z66 : pieceOK 49503 583 (genZ 66) = true := by decide +kernel

theorem piece_z67 : pieceOK 50086 436 (genZ 67) = true := by decide +kernel

theorem piece_z68 : pieceOK 50522 731 (genZ 68) = true := by decide +kernel

theorem piece_z69 : pieceOK 51253 583 (genZ 69) = true := by decide +kernel

theorem piece_z70 : pieceOK 51836 436 (genZ 70) = true := by decide +kernel

theorem piece_tail : pieceOK 52272 2 (genTail) = true := by decide +kernel

theorem piece_edge0 : pieceOK 52274 204 (edgeTags0.map edgeClause) = true := by decide +kernel

theorem piece_edge1 : pieceOK 52478 204 (edgeTags1.map edgeClause) = true := by decide +kernel

theorem piece_edge2 : pieceOK 52682 204 (edgeTags2.map edgeClause) = true := by decide +kernel

end ConvexUnfolding.SectionI.H1Cert
