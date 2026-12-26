import VertexDecision.RoofRun
import VertexDecision.RecordOutput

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

def printed : Records (Plates.Belt R) A.WallIndex A.Bottom U (marks A r k) :=
  let sel := marks A r k
  let out := roof A r k C M F n b sel
  let head := (compile A r k C M F n b).head
  terminal A (order k) (order_all k) r sel out.order (routes A r k)
    out.pos head.M head.t (inputBits n (fixedBits n b) b)

def vertices := (coreVertices A (order k) (order_all k) r (marks A r k)).data

open scoped Classical
attribute [local instance 2000] ordWalls ordDisks
variable {A C M F n b} {task : Prop} {w : U → ℝ}

theorem printed_ok (data : A.PricedData task n C M F w)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b) :
    (printed A r k C M F n b).Result (vertices A r k) task (finalBits n b) := by
  let l := inputBits n (fixedBits n b) b
  let sel := marks A r k
  let out := roof A r k C M F n b sel
  let head := (compile A r k C M F n b).head
  have count : Nat.card (UnitDisk A.WallIndex sel)+1 ≤ l := by
    have size := (A.final_counts sel).2
    unfold l inputBits
    omega
  have z := terminal_ok A (order k) (order_all k) r sel out.order (routes A r k)
    out.pos head.M head.t l count data.size (layout_ok r k data capacity)
  exact ⟨z.vertices,z.faces,z.rows,
    z.coords.mono (coordinateBudget.mono le_rfl (by omega : Fintype.card R ≤ 45*b)),z.correct⟩

end VertexDecision.Scan
