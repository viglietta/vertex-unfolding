import VertexDecision.UniversalMouthEntry

noncomputable section
namespace VertexDecision.Universal.Mouth
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open Distance (samples Box lead sheetArea Routed SameRegion)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {p q : Pt} {s : ℝ} {D : Design Q s} {M : Wire.Sheet u h Q → Motion}

def cap (v c : V2) (d : ℝ) (S : Set V2) := ∀ x ∈ S, dot2 v (x-c) ≤ d

def within (a : Pole) (c : V2) (S : Set V2) : RodKind → Prop
  | .compare => cap a.unit c (23/8) S
  | .bar => cap a.unit c (487/8) S
  | .hinge => cap a.unit c (23/8) S ∧
      (cap a.unit c (7/8) S ∨ cap (east a).unit c 6 S)

theorem separates {a : Pole} {c : V2} {d : ℝ} {S T : Set V2}
    (l : cut a.unit c d S) (r : cap a.unit c d T) : Apart S T := by
  refine .inr (.inr ⟨-a.unit,-d-dot2 a.unit c,?_,?_,?_⟩)
  · cases a <;> simp [Pole.unit,Lock.E,Lock.N]
  · intro x e
    have k := l x e
    simp [dot2] at k ⊢
    linarith only [k]
  intro y e
  have k := r y e
  simp [dot2] at k ⊢
  linarith only [k]

theorem clear {a : Pole} {c : V2} {r : RodKind} {S T : Set V2}
    (l : beyond a c S r) (k : within a c T r) : Apart S T := by
  cases r
  · exact separates l k
  · rcases l with l|⟨e,f⟩
    · exact separates l k.1
    rcases k.2 with w|w
    · exact separates e w
    exact separates f w
  exact separates l k

def Inside (D : Design Q s) (M : Wire.Sheet u h Q → Motion)
    (k : Lattice.Parts Q) :=
  ∀ t : Tap Q, t.port.slot = k.1.val.port.slot → t.port.num = k.1.val.port.num →
    within (poleAt t.port) (focus t.port.slot t.port.num + D.pos t.port.owns)
      (sheetArea M (.inr k)) t.kind

theorem local_clear (r : Routed D M) (k : Lattice.Parts Q) (b : Inside D M k)
    (i : Wire.Frame u h Q) (f : SameRegion (.inl i) (.inr k)) :
    Apart (sheetArea M (.inl i)) (sheetArea M (.inr k)) := by
  obtain ⟨g,x,y⟩ := f
  cases i with
  | inl j =>
    simp only [Distance.sheetBand,Distance.zone,Distance.Band.atGroup] at x y
    cases x.symm.trans y
  | inr e =>
    simp only [Distance.sheetBand,Distance.zone,Distance.Band.atGroup] at x y
    rcases x with x|x
    · cases x.symm.trans y
    have a := Prod.mk.inj (Sum.inr.inj (x.symm.trans y))
    exact clear (sent r e) (b _ a.1 a.2)

end VertexDecision.Universal.Mouth
