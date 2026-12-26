import VertexDecision.KeptTerminal

noncomputable section

namespace VertexDecision.Scan
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

open Cap Cap.Pins Cap.Patch Cap.Outline

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R]
    [DecidableEq U] [DecidableEq K] [DecidableEq R]
    (A : Pins U K R) (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K))
    (C M : R → Tilt.P2) (F : U → Tilt.P2) (n b : ℕ)

attribute [local instance] diskDE edgeDE

open scoped Classical
attribute [local instance 2000] ordWalls ordDisks
variable {A C M F n b} {task : Prop} {w : U → ℝ}

theorem printed_witness (data : A.PricedData task n C M F w)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b) :
    let sel := marks A r k
    let out := roof A r k C M F n b sel
    let head := (compile A r k C M F n b).head
    BuiltWitness A sel out.order (routes A r k) out.pos head.M head.t task
      (printed A r k C M F n b) (vertices A r k) := by
  let l := inputBits n (fixedBits n b) b
  let sel := marks A r k
  let out := roof A r k C M F n b sel
  let head := (compile A r k C M F n b).head
  have count : Nat.card (UnitDisk A.WallIndex sel)+1 ≤ l := by
    have size := (A.final_counts sel).2
    unfold l inputBits
    omega
  exact terminal_witness A (order k) (order_all k) r sel out.order (routes A r k)
    out.pos head.M head.t l count (layout_ok r k data capacity)

end VertexDecision.Scan
