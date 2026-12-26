import VertexDecision.UniversalSupplyZones
import VertexDecision.UniversalSupplyBar
import VertexDecision.UniversalDistanceFormula

noncomputable section
namespace VertexDecision.Universal.Supply
open Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (rate Address)
open VertexDecision.Universal.Distance (Service Routed Bounded Residual)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}

theorem serve (hu : 10^9 ≤ u) (D : Design Q (rate u)) (p : Address Q) : Service D h p := by
  cases e : p.val.dev with
  | check => exact service_check hu D p e
  | hinge => exact service_hinge hu D p e
  | bar => exact service_bar D p e

theorem place (hu : 10^9 ≤ u) (D : Design Q (rate u)) (b : Bounded D (1/100)) :
    ∃ M : Wire.Sheet u h Q → Motion, Routed D M :=
  (Distance.routed_iff hu b).mp (serve hu D)

variable {V : Type} [Fintype V] [RealSystem.Enumeration V]

theorem formula (t : ETR.Formula V) (h : 0 < u) (hu : 10^9 ≤ u)
    (size : ((Reduction.generate t).side:ℤ) ≤ u) :
    (∃ x, t.eval x) ↔
      ∃ (D : Design (Reduction.generate t).equations (rate u))
        (M : Wire.Sheet u h (Reduction.generate t).equations → Motion), Routed D M := by
  rw [Distance.formula t h hu size]
  constructor
  · rintro ⟨D,b,_⟩
    exact ⟨D,place hu D b⟩
  rintro ⟨D,M,r⟩
  exact ⟨D,r.small,fun _ k => D.stations k,Distance.routed_iff hu r.small⟩

theorem routing (t : ETR.Formula V) :
    (∃ x, t.eval x) ↔
      ∃ (D : Design (Reduction.generate t).equations (rate (Distance.denominator t)))
        (M : Wire.Sheet _ (Distance.positive t) (Reduction.generate t).equations → Motion),
        Routed D M :=
  formula t _ (by unfold Distance.denominator; omega) (by unfold Distance.denominator; omega)

end VertexDecision.Universal.Supply
