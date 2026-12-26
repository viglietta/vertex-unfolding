import VertexDecision.Fabricate
import VertexDecision.RecordGrowth

namespace VertexDecision.Scan
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 4096
set_option maxHeartbeats 480000

open Cap Cap.Pins Cap.Patch Cap.Outline


open Cap.Pins.Parameters Tilt

theorem finishCost_mono {n b n' b' : ℕ} (a : n ≤ n') (c : b ≤ b') :
    finishCost n b ≤ finishCost n' b' := by
  have h := fixedBits_mono a c
  apply finishBudget_mono (by gcongr) (by gcongr) (by gcongr)
  unfold inputBits roofBits fieldBits treeBits placeBits layoutBits Tilt.planBits frameBits
    parameterBits precision stageBits
  gcongr

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R]
    [DecidableEq U] [DecidableEq K] [DecidableEq R]
    (A : Pins U K R) (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K))
    (C M : R → Tilt.P2) (F : U → Tilt.P2) (n b : ℕ)

attribute [local instance] diskDE edgeDE

def finishClock : Table × ℕ :=
  let sel := marks A r k
  let out := roof A r k C M F n b sel
  let head := (compile A r k C M F n b).head
  timedTable A (order k) (order_all k) r sel out.order (routes A r k)
    out.pos head.M head.t (inputBits n (fixedBits n b) b)

theorem finishBound (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b) :
    (finishClock A r k C M F n b).1 = fabricate A r k C M F n b ∧
      (finishClock A r k C M F n b).2 ≤ finishCost n b := by
  let sel := marks A r k
  let out := roof A r k C M F n b sel
  let head := (compile A r k C M F n b).head
  have h := timedTable_ok A (order k) (order_all k) r sel out.order (routes A r k)
    out.pos head.M head.t (inputBits n (fixedBits n b) b)
  have e := A.graph.tree_card (A.owner A.root) A.tree
  refine ⟨h.1,h.2.trans (finishBudget_mono (by omega) (by omega) ?_ le_rfl)⟩
  rw [order_size]
  omega

end VertexDecision.Scan
