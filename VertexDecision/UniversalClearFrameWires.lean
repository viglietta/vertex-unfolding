import VertexDecision.UniversalClearFramePairs

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {s r : ℝ}
  {p q : Port} {x y : V2} {z w : Slot} {i j : Fin 8} {a b : Address Q}

open VertexDecision.Universal.Lattice (Pieces StationPart layoutData blockAt read unit)

open VertexDecision.Universal.Wire (Sheet route)
variable {h : 0 < u} {M : Sheet u h Q → Motion} {D : Design Q s}

open VertexDecision.Universal.Wire (Frame)

variable {l t : Frame u h Q}

def Wiring (M : Sheet u h Q → Motion) :=
  ∀ (i : Frame u h Q) (j : Lattice.Parts Q), SameRegion (.inl i) (.inr j) →
    Apart (sheetArea M (.inl i)) (sheetArea M (.inr j))

theorem Routed.frame_clear (r : Routed D M) (i j : Frame u h Q) (ne : i ≠ j) :
    Apart (sheetArea M (.inl i)) (sheetArea M (.inl j)) :=
  r.frame.apart r.small ne

theorem Routed.residual (r : Routed D M) : Residual M ↔ Wiring M :=
  ⟨And.right,fun k => ⟨fun i j d _ => r.frame_clear i j d,k⟩⟩

theorem Routed.with_wires (r : Routed D M) (check : Wiring M) : (route u h Q).board.rigid M :=
  r.rigid (r.residual.mpr check)

theorem Routed.by_station (r : Routed D M)
    (check : ∀ (j : Lattice.Parts Q) (i : Wire.Extra u h Q),
      (lead i).1.port.slot = j.1.val.port.slot → (lead i).1.port.num = j.1.val.port.num →
      Apart (sheetArea M (.inl (.inr i))) (sheetArea M (.inr j))) :
    (route u h Q).board.rigid M := by
  apply r.with_wires
  rintro (k|e) j ⟨g,x,y⟩
  · simp only [sheetBand,zone,Band.atGroup] at x y
    cases x.symm.trans y
  simp only [sheetBand,zone,Band.atGroup] at x y
  rcases x with x|x
  · cases x.symm.trans y
  obtain ⟨l,t⟩ := Prod.mk.inj (Sum.inr.inj (x.symm.trans y))
  exact check j e l t

theorem routing (hu : 10^9 ≤ u) (b : Bounded D (1/100)) (ready : ∀ p, Service D h p)
    (check : ∀ M : Sheet u h Q → Motion, Routed D M → Wiring M) :
    ∃ M, (route u h Q).board.rigid M := by
  obtain ⟨M,r⟩ := (routed_iff hu b).mp ready
  exact ⟨M,r.with_wires (check M r)⟩

theorem Transport.frame_rigid (tr : Transport D M) (b : Bounded D (1/100)) :
    (Wire.frame u h Q).rigid (M ∘ Sum.inl) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p hp
    simp only [Function.comp_apply,tr.same (pin_owners _ hp),Outlet.same _ hp]
  · intro i j ne
    exact scaled_gap (tr.apart b ne)
  intro p hp
  have k := tr.same (weld_owners p hp)
  exact ⟨congrArg Motion.u k,congrArg Motion.v k⟩

theorem frame_realization (hu : 10^9 ≤ u) (size : ((n+3*m:ℕ):ℤ) ≤ u)
    (sat : VertexDecision.Array.Satisfiable Q) :
    ∃ D : Design Q (rate u), Bounded D (1/100) ∧
    ∀ Y : Lattice.Parts Q → Motion,
      (Wire.frame u h Q).rigid (integrate (h:=h) D Y ∘ Sum.inl) := by
  obtain ⟨D,b⟩ := short_design hu size sat
  exact ⟨D,b,fun Y => (integration D Y).frame_rigid b⟩

end VertexDecision.Universal.Distance
