import VertexDecision.UniversalPortBarBound
import VertexDecision.UniversalMouthCuts

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate read unit StationPart blockAt)
open SocketBlock (Piece)
open SocketBlock.Piece

set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
  {x c l t : V2} {long : Bool} {v : XY} {M : Piece → Motion}

variable {s : ℝ} {D : Design Q s} {R : Wire.Sheet u h Q → Motion}

theorem Routed.bar_inside (r : Routed D R) (k : Lattice.Parts Q)
    (d : k.1.val.dev = .bar long) : Mouth.Inside D R k := by
  intro a z i
  have b : a.kind = .bar := by
    have e := a.assigned
    rw [z,i,k.1.val.assigned] at e
    rw [Tap.kind,← Option.some.inj e,d]
    rfl
  have v := a.oriented
  rw [b] at v
  change poleAt a.port = if a.left then Pole.bottom else Pole.top at v
  rw [b,v]
  intro x hx
  obtain ⟨l,t⟩ := endpoints (s:=k.1.val.port.slot) (L:=n+3*m) k.1.val.use
  have q := bar_stock r.large h _ _ _ d _ (r.stations k.1) (r.attached k.1)
    (r.small _ l) (r.small _ t) k.2 x hx
  rw [Port.owns,z,i,Tap.left]
  cases a.port.left <;> simp [Pole.unit,Lock.N,dot2] at q ⊢ <;> linarith only [q]

theorem Routed.bar_apart (r : Routed D R) (k : Lattice.Parts Q)
    (d : k.1.val.dev = .bar long) (i : Wire.Frame u h Q) :
    Apart (sheetArea R (.inl i)) (sheetArea R (.inr k)) :=
  r.other _ _ (Mouth.local_clear r k (r.bar_inside k d) i)

end VertexDecision.Universal.Distance
