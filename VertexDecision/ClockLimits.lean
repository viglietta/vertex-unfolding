import VertexDecision.CompileClock
import VertexDecision.OutlineClock
import VertexDecision.Growth

namespace VertexDecision.Scan
open Cap Cap.Pins Tilt

theorem outlineBudget_mono {r k r' k' : ℕ} (a : r ≤ r') (b : k ≤ k') :
    outlineBudget r k ≤ outlineBudget r' k' := by
  unfold outlineBudget tokenBudget hubBudget
  gcongr

theorem baseBits_mono {n b n' b' : ℕ} (a : n ≤ n') (c : b ≤ b') :
    baseBits n b ≤ baseBits n' b' := by
  unfold baseBits radiusBits treeBits placeBits layoutBits Tilt.planBits frameBits
  gcongr

theorem compileBudget_mono {n b u k r n' b' u' k' r' : ℕ}
    (a : n ≤ n') (c : b ≤ b') (f : u ≤ u') (g : k ≤ k') (t : r ≤ r') :
    compileBudget n b u k r ≤ compileBudget n' b' u' k' r' := by
  have m := baseBits_mono a c
  have p := fixedBits_mono a c
  dsimp only [compileBudget,projectionBudget,leftBudget,Dyadic.Layout.layoutBudget,
    Dyadic.Layout.targetBudget,Dyadic.rateBudget,Dyadic.baseBudget,Dyadic.chooseBudget,
    Dyadic.trials]
  gcongr

def initialBudget (n b : ℕ) :=
  compileBudget n b (4*b) (4*b) (45*b) + outlineBudget (45*b) (4*b)

theorem initialBudget_mono {n b n' b' : ℕ} (a : n ≤ n') (c : b ≤ b') :
    initialBudget n b ≤ initialBudget n' b' := by
  unfold initialBudget
  exact Nat.add_le_add (compileBudget_mono a c (by gcongr) (by gcongr) (by gcongr))
    (outlineBudget_mono (by gcongr) (by gcongr))

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R]
variable [DecidableEq U] [DecidableEq K] [DecidableEq R]

theorem initialBound (A : Pins U K R) (r : R ≃ Fin (Fintype.card R))
    (k : K ≃ Fin (Fintype.card K)) (C M : R → Tilt.P2) (F : U → Tilt.P2)
    (n b : ℕ) (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b) :
    (compileClock A r k C M F n b).2 + (outlineClock A (order k) (order_all k) r).2
      ≤ initialBudget n b := by
  have e := A.graph.tree_card (A.owner A.root) A.tree
  have f := outlineClock_bound A (order k) (order_all k) r
  rw [order_size] at f
  unfold initialBudget
  exact Nat.add_le_add ((compile_bound A r k C M F n b).trans
    (compileBudget_mono le_rfl le_rfl (by omega) (by omega) (by omega)))
    (f.trans (outlineBudget_mono (by omega) (by omega)))

end VertexDecision.Scan
