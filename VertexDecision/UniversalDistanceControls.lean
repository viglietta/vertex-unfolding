import VertexDecision.UniversalDistanceTether
import VertexDecision.UniversalDistanceBar

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {s r : ℝ}
  {p q : Port} {x y : V2} {z w : Slot} {i j : Fin 8} {a b : Address Q}

open VertexDecision.Universal.Lattice (Pieces StationPart layoutData blockAt read unit)

def origin (h : 0 < u) (z : Slot) (i : Fin 8) : (t : Device) → Pieces t → V2
  | .check _ => fun _ => focus z i
  | .hinge => tetherOrigin z
  | .bar long => barOrigin h long (focus z i)

def localCenter (h : 0 < u) (k : Lattice.Parts Q) :=
  origin h k.1.val.port.slot k.1.val.port.num k.1.val.dev k.2

def localControls (h : 0 < u) (k : Lattice.Parts Q) :=
  samples u ((layoutData u h Q).corners k)

theorem device_box (hu : 10^9 ≤ u) (h : 0 < u) (z : Slot) (i : Fin 8) (t : Device) (e : Pieces t) :
    Box (origin h z i t e) 61 (samples u ((Lattice.station u h z i t).data.corners e)) := by
  cases t with
  | check t => exact (panel_box hu z i t e).mono (by norm_num)
  | hinge => exact (tether_box hu z e).mono (by norm_num)
  | bar long => exact bar_box h long z i e

theorem controls_box (hu : 10^9 ≤ u) (h : 0 < u) (k : Lattice.Parts Q) :
    Box (localCenter h k) 61 (localControls h k) :=
  device_box hu h _ _ _ _

def Centered (h : 0 < u) (M : Lattice.Parts Q → Motion) :=
  ∀ k, dist ((M k).go (localCenter h k)) (site k.1) ≤ 55

def area (h : 0 < u) (M : Lattice.Parts Q → Motion) (k : Lattice.Parts Q) :=
  (M k).go '' localControls h k

theorem Centered.cover (hu : 10^9 ≤ u) {h : 0 < u} {M : Lattice.Parts Q → Motion}
    (bound : Centered h M) (k : Lattice.Parts Q) :
    Box (site k.1) 142 (area h M k) :=
  (controls_box hu h k).motion _ (bound k)

theorem Centered.clear (hu : 10^9 ≤ u) {h : 0 < u} {M : Lattice.Parts Q → Motion}
    (bound : Centered h M) {k l : Lattice.Parts Q} (ne : k.1 ≠ l.1) :
    Disjoint (convexHull ℝ (area h M k)) (convexHull ℝ (area h M l)) :=
  (bound.cover hu k).clear (bound.cover hu l) (lt_of_lt_of_le (by norm_num) (address_pitch ne))

theorem Centered.thick (hu : 10^9 ≤ u) {h : 0 < u} {M : Lattice.Parts Q → Motion}
    (bound : Centered h M) {k l : Lattice.Parts Q} (ne : k.1 ≠ l.1) {A B : Set V2}
    (left : ∀ x ∈ A, ∃ y ∈ convexHull ℝ (area h M k), dist x y ≤ 8)
    (right : ∀ x ∈ B, ∃ y ∈ convexHull ℝ (area h M l), dist x y ≤ 8) :
    Disjoint (convexHull ℝ A) (convexHull ℝ B) :=
  ((bound.cover hu k).hull.extend left).stations ((bound.cover hu l).hull.extend right) ne

end VertexDecision.Universal.Distance
