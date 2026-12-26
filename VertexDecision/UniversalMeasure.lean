import VertexDecision.UniversalMeasureExact

noncomputable section
namespace VertexDecision.Universal.Measure
open Flare Ten.End UniversalWrite
open Lock.Plate (hand)
open PhysicalHinge (Direct turn turn_view turn_direct shift shift_view shift_direct)
open Ten.World (Pose)
open Branches (Turn)
open Supply.Bank (input)
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option Elab.async false

variable {d δ t : ℝ} {u : ℤ} {x y o v w : V2} {up b : Bool}

open Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (read unit rate)
open Supply.Bank (climb)
open Brace (Job)
open scoped Classical
set_option synthInstance.maxSize 16384

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {L : ℚ} {h : 0 < u}
    {q : Pull} {a : Turn}

structure Installed (j : Job Q) (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (q : Pull) (Z : Part → Pose) : Prop where
  span : Span (liftAt D j)
  length : sq2 (liftAt D j) = sq2 (input u j.long)
  poses : Arrangement (rims j h large big) (startAt D j) (liftAt D j) (input u j.long) q Z
  corners : ∀ i, Lock.Plate.Perimeter (rims j h large big i)
  sides : ∀ i, (rims j h large big i).length ≤ 10
  joined : ∀ i k s t, Join j h i k s t → hit j h large big Z i s = hit j h large big Z k t
  contacts : ∀ i k, i ≠ k → ∀ x,
    x ∈ face (rims j h large big) Z i ∩ face (rims j h large big) Z k ↔ Joint j h large big Z i k x
  rear : ∀ up b, hit j h large big Z (.face up b) (j.pin u up (.arm b 17)) =
    Trace.focus j.slot j.num + (if up then ((0,50):V2) else (0,-50)) +
      (if up then D.pos j.slot.right else D.pos j.slot.left) + (hand b*q up b,0) + Jaw.rear b

theorem install (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) :
    ∃ a : Turn, a.act (input u j.long) = liftAt D j ∧ ∀ q, Opens q →
      Installed j h large big D q (place (startAt D j) (liftAt D j) a q) := by
  obtain ⟨a,r,g⟩ := simultaneous h large big D j
  obtain ⟨l,w⟩ := spec large D j
  refine ⟨a,r,fun q p => ⟨l,w,g q p,fun i => (chosen j h large big i).rich,
    fun i => (chosen j h large big i).bound,fun _ _ _ _ k => (joined (g q p) k).1,
    fun _ _ ne x => contact_iff (g q p) ne x,?_⟩⟩
  intro up b
  rw [entrance_mark (g q p),rear_shift]

theorem station (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) :
    ∃ a : Turn, ∀ t : ℝ, 0 < t →
      Installed j h large big D (common t) (place (startAt D j) (liftAt D j) a (common t)) := by
  obtain ⟨a,_,k⟩ := install h large big D j
  exact ⟨a,fun _ v => k _ (uniform v)⟩

end VertexDecision.Universal.Measure
