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

theorem piece_z51 : pieceOK 40973 509 (genZ 51) = true := by decide +kernel

theorem piece_z52 : pieceOK 41482 434 (genZ 52) = true := by decide +kernel

theorem piece_z53 : pieceOK 41916 731 (genZ 53) = true := by decide +kernel

theorem piece_z54 : pieceOK 42647 583 (genZ 54) = true := by decide +kernel

theorem piece_z55 : pieceOK 43230 436 (genZ 55) = true := by decide +kernel

theorem piece_z56 : pieceOK 43666 731 (genZ 56) = true := by decide +kernel

theorem piece_z57 : pieceOK 44397 583 (genZ 57) = true := by decide +kernel

theorem piece_z58 : pieceOK 44980 436 (genZ 58) = true := by decide +kernel

theorem piece_z59 : pieceOK 45416 659 (genZ 59) = true := by decide +kernel

theorem piece_z60 : pieceOK 46075 511 (genZ 60) = true := by decide +kernel

theorem piece_z61 : pieceOK 46586 436 (genZ 61) = true := by decide +kernel

theorem piece_z62 : pieceOK 47022 731 (genZ 62) = true := by decide +kernel

end ConvexUnfolding.SectionI.H1Cert
