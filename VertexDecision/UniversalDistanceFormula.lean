import VertexDecision.UniversalDistanceBridge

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

def ReadyAt (h : 0 < u) (Q : Fin m → Equation (Fin n)) :=
  ∃ D : Design Q (rate u), Bounded D (1/100) ∧
    (∀ τ : ℝ, 0 < τ → D.Stations τ) ∧
    ((∀ p, Service D h p) ↔ ∃ M : Sheet u h Q → Motion, Routed D M)

theorem prepared (hu : 10^9 ≤ u) (size : ((n+3*m:ℕ):ℤ) ≤ u) :
    VertexDecision.Array.Satisfiable Q ↔ ReadyAt h Q := by
  constructor
  · intro sat
    obtain ⟨D,b⟩ := short_design hu size sat
    exact ⟨D,b,fun _ w => D.stations w,routed_iff hu b⟩
  rintro ⟨D,_⟩
  exact VertexDecision.Array.read D.scale.positive D.scale.tiny D.layout

variable {V : Type} [Fintype V] [RealSystem.Enumeration V]

theorem formula (t : ETR.Formula V) (h : 0 < u) (hu : 10^9 ≤ u)
    (size : ((Reduction.generate t).side:ℤ) ≤ u) :
    (∃ x, t.eval x) ↔ ReadyAt h (Reduction.generate t).equations :=
  (Reduction.equations_iff t).trans (prepared hu size)

def denominator (t : ETR.Formula V) : ℤ := 10^9 + (Reduction.generate t).side

theorem positive (t : ETR.Formula V) : 0 < denominator t := by
  unfold denominator
  positivity

theorem formula_ready (t : ETR.Formula V) :
    (∃ x, t.eval x) ↔ ReadyAt (positive t) (Reduction.generate t).equations :=
  formula t _ (by unfold denominator; omega) (by unfold denominator; omega)

theorem denominator_size (t : ETR.Formula V) {k : ℕ} (small : RealSystem.Circuit.bits k t) :
    denominator t ≤ 10^9 + ((416 + 295*(Fintype.card V + t.size*(6*k+12)+1):ℕ):ℤ) :=
  add_le_add le_rfl (by exact_mod_cast Reduction.generate_size t small)

end VertexDecision.Universal.Distance
