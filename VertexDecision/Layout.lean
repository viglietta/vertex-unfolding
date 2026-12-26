import VertexDecision.SkeletonChart
import VertexDecision.GridCompute

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Cap Tilt VertexDecision.Array RealSystem
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 700000

structure Constants where
  bits : ℕ
  rotation : ℚ
  spread : ℚ
  signs : Scan.Signs

abbrev boards {m n : ℕ} (Q : Fin m → Equation (Fin n)) :=
  skeleton Q (Scale.fourth fixed_tiny.1 fixed_tiny.sm)

abbrev printKit {m n : ℕ} (Q : Fin m → Equation (Fin n)) := machine Q fixed_tiny

def boardPins {m n : ℕ} (Q : Fin m → Equation (Fin n)) :=
  (printKit Q).pins.withRoot (westAnchor Q fixed_tiny) (westAnchor_ok Q fixed_tiny).1

def layout {m n : ℕ} (d : Constants) (Q : Fin m → Equation (Fin n))
    (e : (boards Q).Arm ≃ Fin (Fintype.card (boards Q).Arm)) :=
  (boards Q).chart fixed_tiny (westAnchor Q fixed_tiny) (Scan.order e)
    d.signs d.rotation d.spread

theorem layout_exists :
    ∃ d : Constants, ∀ {V : Type} [Fintype V] [Enumeration V] (t : ETR.Formula V),
      let Q := (Reduction.generate t).equations
      ∀ e, let T := layout d Q e
           (boardPins Q).PricedData (∃ x, t.eval x) d.bits T.1 T.2.1 T.2.2
             (sizeAt (boards Q).kind fixedS) := by
  let X := Library.points (fixedS^4) fixedS
  obtain ⟨n,q,B,cfg⟩ := Pins.Catalog.prepare X (Library.widths fixedS)
    (Library.width_exact fixed_exact)
  refine ⟨⟨n,q,B,Pins.Catalog.signs (X.image (Tilt.spin q))⟩,?_⟩
  intro V _ _ t Q e
  let G := boards Q
  let A := printKit Q
  have west := westAnchor_ok Q fixed_tiny
  apply G.chart_ok fixed_tiny cfg fixed_exact (compatible Q (fixedS^4))
    (board_rational Q (fixed_exact.pow 4)) (Library.covers Q (fixedS^4))
    (westAnchor Q fixed_tiny) west.1 (u:=.inl (westTile _)) rfl _ _ (Scan.order e) (Scan.order_all e)
  · intro sat
    obtain ⟨f,y,z⟩ := west.2 ((Reduction.equations_iff t).mp sat)
    exact ⟨f,(G.installed fixed_tiny f).mpr y,z⟩
  · intro f a
    exact (installed_real_iff t fixed_tiny).mp ⟨f,(G.installed fixed_tiny f).mp a⟩

end VertexDecision.Trace.Build
