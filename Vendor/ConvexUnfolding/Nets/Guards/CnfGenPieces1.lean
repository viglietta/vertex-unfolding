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

theorem piece_z15 : pieceOK 16751 806 (genZ 15) = true := by decide +kernel

theorem piece_z16 : pieceOK 17557 657 (genZ 16) = true := by decide +kernel

theorem piece_z17 : pieceOK 18214 878 (genZ 17) = true := by decide +kernel

theorem piece_z18 : pieceOK 19092 731 (genZ 18) = true := by decide +kernel

theorem piece_z19 : pieceOK 19823 2674 (genZ 19) = true := by decide +kernel

theorem piece_z20 : pieceOK 22497 1261 (genZ 20) = true := by decide +kernel

theorem piece_z21 : pieceOK 23758 659 (genZ 21) = true := by decide +kernel

theorem piece_z22 : pieceOK 24417 731 (genZ 22) = true := by decide +kernel

theorem piece_z23 : pieceOK 25148 731 (genZ 23) = true := by decide +kernel

theorem piece_z24 : pieceOK 25879 583 (genZ 24) = true := by decide +kernel

theorem piece_z25 : pieceOK 26462 436 (genZ 25) = true := by decide +kernel

theorem piece_z26 : pieceOK 26898 659 (genZ 26) = true := by decide +kernel

end ConvexUnfolding.SectionI.H1Cert
