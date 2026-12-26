import VertexDecision.UniversalMouthStock

noncomputable section
namespace VertexDecision.Universal.Mouth
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open Distance (samples Attached Routed)
open VertexDecision.Universal.Lattice (Member unit rate station Pieces)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {z : Slot} {l r : V2} {i : Fin 8} {D : Design Q (rate u)} {R : Wire.Sheet u h Q → Motion}

def both (a b : V2) (S : Set V2) :=
  within .top a S .hinge ∧ within .bottom b S .hinge

theorem window_clear {a b : V2} {S : Set V2} (e : Member)
    (g : ∀ x ∈ S, window a b e x) : both a b S := by
  by_cases f : e = .top ∨ e = .low
  · refine ⟨⟨?_,.inr ?_⟩,?_,.inr ?_⟩
    all_goals
      intro x hx
      have v := g x hx
      simp [window,f,Pole.unit,east,Lock.N,Lock.E,dot2] at v ⊢
      linarith only [v]
  refine ⟨⟨?_,.inl ?_⟩,?_,.inl ?_⟩
  all_goals
    intro x hx
    have v := g x hx
    simp [window,f,Pole.unit,Lock.N,dot2] at v ⊢
    linarith only [v]

theorem hinge_stock (hu : 10^9 ≤ u) (h : 0 < u) (z : Slot) (i : Fin 8) (d : Device)
    (key : d = .hinge) (index : i = 3)
    (M : Pieces d → Motion) (e : (station u h z i d).data.rigid M)
    (a : Attached u (station u h z i d) M l r)
    (lo : Slide.Near (1/100) l) (hi : Slide.Near (1/100) r) (k : Pieces d) :
    both (focus z i+l) (focus z i+r)
      ((scaledM (unit u) M k).go '' samples u (Wire.stock u h z i d k)) := by
  subst d i
  exact window_clear k (controlled hu e a lo hi k)

theorem inside_hinge (r : Routed D R) (k : Lattice.Parts Q)
    (d : k.1.val.dev = .hinge) : Inside D R k := by
  intro a z i
  have b : a.kind = .hinge := by
    have e := a.assigned
    rw [z,i,k.1.val.assigned] at e
    rw [Tap.kind,← Option.some.inj e,d]
    rfl
  have v := a.oriented
  rw [b] at v
  change poleAt a.port = if a.left then Pole.top else Pole.bottom at v
  obtain ⟨l,t⟩ := endpoints (s:=k.1.val.port.slot) (L:=n+3*m) k.1.val.use
  have q := hinge_stock r.large h _ _ _ d (Distance.hinge_index k.1 d) _
    (r.stations k.1) (r.attached k.1) (r.small _ l) (r.small _ t) k.2
  rw [b,v,Port.owns,z,i,Tap.left]
  cases a.port.left
  · exact q.2
  exact q.1

end VertexDecision.Universal.Mouth
