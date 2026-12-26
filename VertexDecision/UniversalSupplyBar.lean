import VertexDecision.UniversalSupplyBarModel
import VertexDecision.Assemble

noncomputable section
namespace VertexDecision.Universal.Supply
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (rate Address)
open VertexDecision.Universal.Distance (Service)

variable {m n : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {z : Slot} {i : Fin 8} {long : Bool}

namespace Bank

theorem condition (D : Design Q (rate u)) (use : z.used (n+3*m))
    (e : Build.code Q z i = some (.bar long)) :
    let d := climb (D.pos z.left) (D.pos z.right)
    Proper d ∧ sq2 d = sq2 (input u long) := by
  obtain ⟨_,p,q,rfl,v⟩ := Design.bar_key e
  let w := Slot.diagonal p q
  have x : |(D.diff w).1| ≤ 1/10000000 := by
    rw [D.diag use.1 use.2]
    exact (D.sx use.1).trans (by linarith [D.scale.drift])
  have y : |(D.diff w).2| ≤ 1/10000 := by
    rw [D.diag use.1 use.2]
    exact (D.sy use.2).trans (by linarith [D.scale.drift])
  have k : |if long then rate u^4 else 0| ≤ 1/1000 := by
    split <;> rw [abs_le] <;> constructor <;> linarith [D.scale.tiny,D.scale.positive]
  have r : VertexDecision.Socket.Test (D.diff w).1 (D.diff w).2
      (if long then rate u^4 else 0) := by
    simp only [w,Design.diff,Slot.left,Slot.right,Design.pos_main]
    exact D.requested v
  have g := (VertexDecision.Socket.test_iff x y k).mp r
  intro d
  refine ⟨⟨x,?_,?_⟩,?_⟩
  · change 99 ≤ 100+(D.diff w).2
    linarith only [(abs_le.mp y).1]
  · change 100+(D.diff w).2 ≤ 101
    linarith only [(abs_le.mp y).2]
  change sq2 ((D.diff w).1,100+(D.diff w).2) = _
  simp only [sq2,dot2,input]
  linarith only [g]

theorem service (h : 0 < u) (D : Design Q (rate u)) (use : z.used (n+3*m))
    (e : Build.code Q z i = some (.bar long)) :
    let B := Lattice.station u h z i (.bar long)
    ∃ M, B.data.rigid M ∧ Distance.Attached u B M (D.pos z.left) (D.pos z.right) := by
  obtain ⟨t,len⟩ := condition D use e
  have pos : 0 < sq2 (input u long) := by
    simp only [sq2,dot2,input]
    nlinarith [sq_nonneg (if long then rate u^4 else 0)]
  obtain ⟨a,g,_⟩ := Retreat.seek pos len
  exact installed h (Lattice.focus u z i-Lattice.grid u (0,50)) t g

end Bank

theorem service_bar (D : Design Q (rate u)) (p : Address Q) (e : p.val.dev = .bar long) :
    Service D h p := by
  have live : p.val.port.slot.used (n+3*m) := p.val.use
  have a := p.val.assigned.trans (congrArg some e)
  unfold Service Lattice.blockAt Lattice.StationPart
  rw [e]
  exact Bank.service h D live a

end VertexDecision.Universal.Supply
