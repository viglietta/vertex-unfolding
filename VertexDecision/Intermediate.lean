import VertexDecision.StageBounds
import VertexDecision.DecisionBounds

noncomputable section
namespace VertexDecision.Trace.Build
open RealSystem Cap Scan
open scoped Classical
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 300000

variable {V : Type} [Fintype V] [Enumeration V]

def intermediate (d : Constants) (t : ETR.Formula V) : Prop :=
  let Q := (Reduction.generate t).equations
  let x := (front t d).1
  Widths (boardPins Q) (flagId Q) (armId Q)
    x.1 x.2.1 x.2.2 d.bits (area (inputLength t))

def widthBase (d : Constants) := widthBound d.bits 1 * area 1^22

theorem uniform_width (d : Constants) {s : ℕ} (h : 1 ≤ s) :
    widthBound d.bits (area s) ≤ widthBase d*s^44 :=
  growth_square h (width_growth (positive_area s) _)

def Ready (d : Constants) := ∀ {V : Type} [Fintype V] [RealSystem.Enumeration V] (t : ETR.Formula V),
      let Q := (Reduction.generate t).equations
      let T := coordinates Q d
      (boardPins Q).PricedData (∃ x, t.eval x) d.bits T.1 T.2.1 T.2.2
        (sizeAt (boards Q).kind fixedS)

theorem ready : ∃ d, Ready d := coordinates_ok

theorem Ready.widths_ok {d : Constants} (h : Ready d) (t : ETR.Formula V) :
    intermediate d t := by
  dsimp only [intermediate]
  rw [(front_ok t d).1]
  exact widths (flagId _) (armId _) (h t) (count_by_length t)

theorem Ready.cost_ok {d : Constants} (ok : Ready d) (t : ETR.Formula V) :
    let b := area (inputLength t)
    let z := run d t
    z.1.Describes (∃ x, t.eval x) (Pins.finalBits d.bits b) ∧
    z.1.Small b ∧ z.2 ≤ cost d b := by
  intro b
  have h := assembled_ok (flagId _) (armId _) (ok t) (count_by_length t)
  have c := fabricate_ok (flagId _) (armId _) (ok t) (count_by_length t)
  dsimp only [run]
  rw [(front_ok t d).1,h.1]
  exact ⟨c.1,c.2,Nat.add_le_add (front_ok t d).2 h.2⟩

theorem Ready.correct {d : Constants} (a : Ready d) : Reduces d := by
  intro V _ _ t s z
  exact combine d s (Nat.succ_pos _) (a.cost_ok t).1 (a.cost_ok t).2.1 (a.cost_ok t).2.2

theorem uniform_reduction :
    ∃ d : Constants, Reduces d ∧
      ∀ {V : Type} [Fintype V] [Enumeration V] (t : ETR.Formula V),
        intermediate d t ∧
        widthBound d.bits (area (inputLength t)) ≤ widthBase d*(inputLength t)^44 := by
  obtain ⟨d,ok⟩ := ready
  exact ⟨d,ok.correct,fun t => ⟨ok.widths_ok t,uniform_width d (Nat.succ_pos _)⟩⟩

end VertexDecision.Trace.Build
