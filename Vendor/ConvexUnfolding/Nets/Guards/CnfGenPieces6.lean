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

theorem piece_edge3 : pieceOK 52886 201 (edgeTags3.map edgeClause) = true := by decide +kernel

theorem piece_hub : pieceOK 53087 7 (hubTags.map hubClause) = true := by decide +kernel

end ConvexUnfolding.SectionI.H1Cert
