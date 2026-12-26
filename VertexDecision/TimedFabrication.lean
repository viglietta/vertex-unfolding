import VertexDecision.FinishClock
import VertexDecision.RoofGrowth
import VertexDecision.ClockGrowth

namespace VertexDecision.Scan
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Cap Cap.Pins Cap.Patch Cap.Outline

def assembledCost (n b : ℕ) := initialBudget n b + roofCost n b + finishCost n b

theorem assembledGrowth {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    Growth s (assembledCost n s) (assembledCost n 1) 22 := by
  have e : Growth s (finishCost n s) (finishCost n 1) 22 := finishCost_growth hs n
  exact ((initialGrowth hs n).add (roofCost_growth hs n) hs).add e hs

theorem roofCost_mono {n b n' b' : ℕ} (a : n ≤ n') (c : b ≤ b') :
    roofCost n b ≤ roofCost n' b' := by
  have h := fixedBits_mono a c
  apply Nat.add_le_add (route_mono (by gcongr))
  dsimp only [roofBudget,projectionBudget,leftBudget,localWork,precision,stageBits]
  gcongr

theorem assembledCost_mono {n b n' b' : ℕ} (a : n ≤ n') (c : b ≤ b') :
    assembledCost n b ≤ assembledCost n' b' :=
  Nat.add_le_add (Nat.add_le_add (initialBudget_mono a c) (roofCost_mono a c))
    (finishCost_mono a c)

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R]
    [DecidableEq U] [DecidableEq K] [DecidableEq R]
    (A : Pins U K R) (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K))
    (C M : R → Tilt.P2) (F : U → Tilt.P2) (n b : ℕ)

attribute [local instance] diskDE edgeDE

def assembled : Table × ℕ :=
  let g := compileClock A r k C M F n b
  let a := outlineClock A (order k) (order_all k) r
  let t := routeClock A r k
  let y := roofClock A r k M F n b g.1 t.1.1
  let h := g.1.head
  let z := timedTable A (order k) (order_all k) r t.1.1 y.1.order t.1.2
    y.1.pos h.M h.t (inputBits n (fixedBits n b) b)
  (z.1,(g.2+a.2)+(t.2+y.2)+z.2)

variable {A C M F n b} {task : Prop} {w : U → ℝ}

theorem assembled_ok (data : A.PricedData task n C M F w)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b) :
    (assembled A r k C M F n b).1 = fabricate A r k C M F n b ∧
    (assembled A r k C M F n b).2 ≤ assembledCost n b := by
  have g := initialBound A r k C M F n b capacity
  have t := routeClock_ok A r k
  have y := roofClock_ok A r k M F n b C (marks A r k)
  have z := finishBound A r k C M F n b capacity
  have e := A.graph.tree_card (A.owner A.root) A.tree
  have hk : Fintype.card K ≤ 4*b := by omega
  have hr : Fintype.card R ≤ 45*b := by omega
  dsimp only [assembled]
  rw [compileClock_eq data capacity r k (marks A r k),t.1]
  dsimp only
  rw [y.1]
  exact ⟨z.1,Nat.add_le_add (Nat.add_le_add g (Nat.add_le_add
    (t.2.trans (route_mono hr)) (y.2.trans (roofBudget_mono hk hr)))) z.2⟩

end VertexDecision.Scan
