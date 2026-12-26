import VertexDecision.UniversalSweepCross

noncomputable section
namespace VertexDecision.Universal.Travel
open Flare Tilt Cap Relation Decor
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {F : Type} {D : Board F} {u : ℤ} {L : ℚ} {active : F → Bool}
    {flag : Weld D → Bool}

structure Menu (D : Board F) (active : F → Bool) (L : ℚ) where
  xs : F → List V2
  old : F → XY → V2
  side : F → XY → Bool → V2
  item : ∀ i, Profile (xs i)
  slot : ∀ i, active i = true → ∀ x j,
    (item i).limit (side i x j) ≤ Stock.RowAxis.width L ∧ Stock.RowAxis.width L ≤ (item i).width

namespace Menu
variable (m : Menu D active L)

def accepts (i : F) (x : XY) := (m.item i).can (m.old i x)

def attached := ∀ k ∈ D.pins, Projection D m.xs m.old m.item k

def reached (root : F) := ∀ i, ReflTransGen (Via D m.accepts) root i

variable [Fintype F] [DecidableEq F] (p : Printer.PrintOrder D)
    {f : Weld p.data.D → Bool} (a : Sound p.data.D)

def shape (q : Rims f) :=
  q.rim = (fun i => m.xs (p.rank.symm i)) ∧
  q.old = (fun i => m.old (p.rank.symm i)) ∧
  ∀ z, q.side z = m.side (p.rank.symm (main f z false)) (anchor a z)

theorem plan {q : Rims f} (form : m.shape p a q) (bound : m.attached)
    (run : ∀ z, active (p.rank.symm (main f z false)) = true)
    {root : F} (h : m.reached root) :
    ∃ s : Plan q L, ∀ i, ReflTransGen (Via p.data.D s.enter) (p.rank root) i := by
  rcases q with ⟨rim,rich,old,side,g,k,y,v,z⟩
  change (rim = _) ∧ (old = _) ∧ (∀ w, side w = _) at form
  obtain ⟨rfl',rfl'',t⟩ := form
  subst rim old
  refine ⟨⟨fun i => m.item (p.rank.symm i),numbered_pin p bound,?_,?_⟩,
    numbered_path p (f:=m.accepts) h⟩
  · intro w j
    simp only [t]
    exact (m.slot _ (run w) (anchor a w) j).1
  exact fun w => (m.slot _ (run w) (anchor a w) false).2

theorem realize {q : Rims f} (s : Seating q a L) (form : m.shape p a q) (bound : m.attached)
    (run : ∀ z, active (p.rank.symm (main f z false)) = true)
    {root : F} (h : m.reached root)
    (c : Exclusive.Clear p.data.D.pins) (o : Fin p.data.n) (t : p.data.D.graph.Tree)
    (big : 40000 ≤ L) (d : ℕ) (eq : ∀ w, s.size w = Fabric.factor L)
    [Nonempty (Fin p.data.n)] :
    let A := s.full o t c big d
    ∃ (P : A.pins.Ancestry) (C : A.Flag → P2) (w : Face p.data.D d → ℝ),
      P.root = .inl (p.rank root) ∧ A.Scaled (real2 ∘ C) ∧ Pins.Prototype P C w := by
  obtain ⟨j,g⟩ := m.plan p a form bound run h
  exact j.realize c o t big d s eq g

end Menu
end VertexDecision.Universal.Travel
