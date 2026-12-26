import VertexDecision.Fabricate
import VertexDecision.BoardListing
import VertexDecision.PolynomialOutput
import VertexDecision.ReadTable
import VertexDecision.NumberedGates
import VertexDecision.BoardLength

noncomputable section
namespace VertexDecision
open Cap RealSystem
open scoped Classical
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 950000

namespace Trace.Build

variable {V : Type} [Fintype V] [Enumeration V]

def surface (d : Constants) (t : ETR.Formula V) : Table :=
  let Q := (Reduction.generate t).equations
  let T := coordinates Q d
  Scan.fabricate (boardPins Q) (flagId Q) (armId Q) T.1 T.2.1 T.2.2 d.bits (area (inputLength t))

theorem surface_exists :
    ∃ d : Constants, ∀ {V : Type} [Fintype V] [Enumeration V] (t : ETR.Formula V),
      let b := area (inputLength t)
      (surface d t).Describes (∃ x, t.eval x) (Pins.finalBits d.bits b) ∧
      (surface d t).Small b := by
  obtain ⟨d,ok⟩ := coordinates_ok
  refine ⟨d,?_⟩
  intro V _ _ t
  exact Scan.fabricate_ok (flagId _) (armId _) (ok t) (count_by_length t)

end Trace.Build

open Trace.Build

theorem uniform_output :
    ∃ (d : Constants) (c : ℕ), ∀ {V : Type} [Fintype V] [Enumeration V] (t : ETR.Formula V),
      let s := inputLength t
      let y := surface d t
      y.Describes (∃ x, t.eval x) (c*s^44) ∧
      y.rows.length + y.coordinates.length ≤ c*s^2 ∧
      ((∃ x, t.eval x) ↔ y.unfolds) := by
  obtain ⟨d,ok⟩ := surface_exists
  let a := 849289 * area 1
  let b := Pins.finalBits d.bits 1 * area 1 ^ 22
  refine ⟨d,a+b,?_⟩
  intro V _ _ t s y
  have p : 1 ≤ s := Nat.succ_pos _
  have h : y.Describes (∃ x, t.eval x) (Pins.finalBits d.bits (area s)) := (ok t).1
  have f : y.Small (area s) := (ok t).2
  refine ⟨?_,?_,h.iff⟩
  · obtain ⟨P,r,e,u,v⟩ := h
    exact ⟨P,r,e.mono ((bits_growth d.bits p).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))),u,v⟩
  · have x : y.rows.length+y.coordinates.length ≤ 849289*area s := by
      unfold Table.Small at f
      omega
    exact x.trans ((Nat.mul_le_mul_left 849289 (area_growth p)).trans
      ((Nat.mul_assoc _ _ _).symm.le.trans (Nat.mul_le_mul_right _ (Nat.le_add_right a b))))

end VertexDecision
