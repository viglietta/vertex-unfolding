import VertexDecision.StoredClock

namespace VertexDecision.Scan
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 4096
set_option maxHeartbeats 540000
open Cap Cap.Pins Cap.Patch Cap.Outline

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R]
    [DecidableEq U] [DecidableEq K] [DecidableEq R]
    (A : Pins U K R) (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K))
    (C M : R → Tilt.P2) (F : U → Tilt.P2) (n b : ℕ)

attribute [local instance] diskDE edgeDE

def storedAssembly : Table × ℕ :=
  let g := compileClock A r k C M F n b
  let a := outlineClock A (order k) (order_all k) r
  let t := routeClock A r k
  let y := storedClock A r k M F n b g.1 t.1.1
  let h := g.1.head
  let z := timedTable A (order k) (order_all k) r t.1.1 y.1.order t.1.2
    y.1.pos h.M h.t (inputBits n (fixedBits n b) b)
  (z.1,(g.2+a.2)+(t.2+y.2)+z.2)


private theorem add_side {x x' w : ℕ} (a b z : ℕ) (h : x ≤ x'+w) :
    a+(b+x)+z ≤ a+(b+x')+z+w := by omega

theorem storedAssembly_agrees :
    let a := storedAssembly A r k C M F n b
    let z := assembled A r k C M F n b
    a.1 = z.1 ∧ a.2 ≤ z.2+recordBudget (Fintype.card R) := by
  have h := storedClock_agrees A r k M F n b (compileClock A r k C M F n b).1
    (routeClock A r k).1.1
  dsimp only [storedAssembly,assembled]
  rw [h.1]
  exact ⟨rfl,add_side _ _ _ h.2⟩

def storedBudget (n b : ℕ) := assembledCost n b + recordBudget (45*b)

theorem storedGrowth {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    Growth s (storedBudget n s) (storedBudget n 1) 22 :=
  (assembledGrowth hs n).add (record_growth hs) hs

variable {A C M F n b} {task : Prop} {w : U → ℝ}

theorem storedAssembly_ok (data : A.PricedData task n C M F w)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b) :
    (storedAssembly A r k C M F n b).1 = fabricate A r k C M F n b ∧
    (storedAssembly A r k C M F n b).2 ≤ storedBudget n b := by
  have p := storedAssembly_agrees A r k C M F n b
  have q := assembled_ok r k data capacity
  exact ⟨p.1.trans q.1,p.2.trans (Nat.add_le_add q.2 (recordBudget_mono (by omega)))⟩

end VertexDecision.Scan
