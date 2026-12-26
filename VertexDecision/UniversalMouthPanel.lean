import VertexDecision.UniversalMouthPanelLimits

noncomputable section
namespace VertexDecision.Universal.Mouth
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open Distance (samples sheetArea Routed)
open VertexDecision.Universal.Lattice (rate unit Exact station Pieces)
open Ten.Contact (compareCore rear)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {D : Design Q (Lattice.rate u)} {M : Wire.Sheet u h Q → Motion}
    {z : Slot} {i : Fin 8} {t : Build.Test}

theorem check_stock (hu : 10^9 ≤ u) (h : 0 < u) (z : Slot) (i : Fin 8) {l r : V2}
    {d : Device} (key : d = .check t) (Y : Pieces d → Motion)
    (a : Distance.Attached u (station u h z i d) Y l r)
    (lo : Slide.Near (1/100) l) (hi : Slide.Near (1/100) r) (j : Pieces d) :
    PairCap (inward z i) (focus z i) l r
      ((scaledM (unit u) Y j).go '' samples u (Wire.stock u h z i d j)) := by
  subst d
  obtain ⟨x,y⟩ := Lattice.panel_exact h z i t
  have b := Lattice.incline_bound i t
  have f := Ten.Contact.panel_axes z i
  have g : |t.rise (rate u^4)| ≤ 1/10 := by
    apply (Lattice.rise_bound u t).trans
    have w := Lattice.tiny hu
    have e := pow_le_pow_left₀ w.1.le w.2 4
    rw [← pow_mul,show (2:ℕ)*2 = 4 by decide]
    linarith only [e]
  have empty : Wire.extra u z (.check t) j = [] := rfl
  rw [Wire.stock,empty,List.append_nil]
  change Bool at j
  cases j
  · apply core_caps (k:=0) h f b (by norm_num) lo hi _ (a.1 _ (.head _))
    rw [zero_smul,add_zero]
    exact x
  rw [sub_eq_add_neg,← smul_neg] at y
  have c := core_caps (Y:=scaledM (unit u) Y true) h (Lock.Plate.axes_neg f)
    b g hi lo y (a.2 _ (.head _))
  rw [PairCap,neg_neg] at c
  exact c.symm

theorem inside_check (r : Routed D M) (k : Lattice.Parts Q)
    (d : k.1.val.dev = .check t) : Inside D M k := by
  intro a z i
  have b : a.kind = .compare := by
    have e := a.assigned
    rw [z,i,k.1.val.assigned] at e
    rw [Tap.kind,← Option.some.inj e,d]
    rfl
  obtain ⟨l,s⟩ := endpoints (s:=k.1.val.port.slot) (L:=n+3*m) k.1.val.use
  have q := check_stock r.large h _ _ d _ (r.attached k.1) (r.small _ l) (r.small _ s) k.2
  have x : -(firstPort k.1.val.port.slot k.1.val.port.num).outward =
      inward k.1.val.port.slot k.1.val.port.num :=
    Supply.axial (k.1.val.assigned.trans (congrArg some d))
  rw [b,within,pole_out]
  rcases Port.same (p:=firstPort k.1.val.port.slot k.1.val.port.num) (q:=a.port)
      z.symm i.symm with e|e
  · rw [e,show (firstPort k.1.val.port.slot k.1.val.port.num).outward =
        -inward k.1.val.port.slot k.1.val.port.num by rw [← x,neg_neg]]
    exact q.1
  rw [e,Port.peer_outward,x]
  exact q.2

end VertexDecision.Universal.Mouth
