import VertexDecision.UniversalSupplyPair

noncomputable section
namespace VertexDecision.Universal.Supply
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (rate Address station)
open VertexDecision.Universal.Distance (shiftMotion shift_motion Attached Service)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ}
  {z : Slot} {i : Fin 8} {t : Build.Test} {h : 0 < u}

def placements (u : ℤ) (a b : V2) (c : Bool) :=
  if c then shiftMotion u b else shiftMotion u a

theorem checks (hu : 10^9 ≤ u) (D : Design Q (rate u))
    (live : z.used (n+3*m)) (a : Build.code Q z i = some (.check t)) :
    let M := placements u (D.pos z.left) (D.pos z.right)
    (Lattice.panel u z i t).data.rigid M ∧
      Attached u (Lattice.panel u z i t) M (D.pos z.left) (D.pos z.right) := by
  have pos := Lattice.positive hu
  have sm := Lattice.tiny hu
  have b : |t.rise (rate u^4)| ≤ 1 := by
    apply (Lattice.rise_bound u t).trans
    have e := pow_le_pow_left₀ sm.1.le sm.2 4
    rw [← pow_mul,show (2:ℕ)*2 = 4 by decide]
    linarith only [e]
  obtain ⟨l,r⟩ := Lattice.panel_exact pos z i t
  have g := separate pos (Ten.Contact.panel_axes z i) b l r (gap D live a)
  refine ⟨⟨⟨fun _ k => (List.not_mem_nil k).elim,?_⟩,fun _ k => (List.not_mem_nil k).elim⟩,?_,?_⟩
  · rintro (_|_) (_|_) ne
    · contradiction
    · exact g
    · exact g.symm
    contradiction
  · intro j c
    obtain rfl : j = false := List.mem_singleton.mp c
    exact shift_motion pos _
  intro j c
  obtain rfl : j = true := List.mem_singleton.mp c
  exact shift_motion pos _

theorem service_check (hu : 10^9 ≤ u) (D : Design Q (rate u))
    (p : Address Q) (e : p.val.dev = .check t) : Service D h p := by
  have live : p.val.port.slot.used (n+3*m) := p.val.use
  have a := p.val.assigned.trans (congrArg some e)
  unfold Service Lattice.blockAt Lattice.StationPart
  rw [e]
  exact ⟨placements u (D.pos p.val.port.slot.left) (D.pos p.val.port.slot.right),checks hu D live a⟩

end VertexDecision.Universal.Supply
