import VertexDecision.UniversalWideTimeFlip
import VertexDecision.UniversalFlipSpace

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.WideTime
open Flare Trace Trace.Build Tilt Fabric
open VertexDecision.Array (Equation)
open Decor (Weld Sound)
open Decor.Time (BaseData Job Request)
open Printer
open VertexDecision.Universal.Lattice.Time.SourceTable (scale pos scaleT)
open VertexDecision.Universal.Lattice.Time (Point)
open scoped Classical

set_option maxHeartbeats 550000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false



open VertexMachine.Param (Names named Maps PinsTime)
open VertexMachine.Board (Given)
variable {A B : Type} {w : A → Word} {v : B → Word} {s : A → Folio}

theorem mirrorT {f : A → Bool} {x : A → P2} (p : Bit w f) (h : Fast w fun i => xy (x i)) :
    Fast w fun i => xy ((x i).1,if f i then -(x i).2 else (x i).2) := by
  have q : Qval w fun i => (x i).2 := right h
  exact (left h).pair ((p.branch (VertexMachine.Param.negQ q) q).change fun i => by split <;> rfl)

def reflected {s : Folio} (b : Reversal s) (c : Projection s) := (pins s).reprint b c.planar

def reverseTable {s : Folio} (b : Reversal s) (c : Projection s) :=
  Scan.fabricate (flipped b) (rank s) s.req.job.strutIndex
    (reflected b c) c.turned c.axis c.bits (measured s)

theorem reverseT (t : Fast w fun x => readout (s x)) {b : ∀ x, Reversal (s x)}
    (m : Maps w (fun x => label (s x)) (fun _ => bitrow) b)
    {c : ∀ x, Projection (s x)} (u : Fast w fun x => projectionRows (c x)) :
    Fast w fun x => Binary.table (reverseTable (b x) (c x)) := by
  refine (flippedT t m).fabricateT (C:=fun x => reflected (b x) (c x))
    (M:=fun x => (c x).turned) (F:=fun x => (c x).axis) (left u) (measuredT t) ?_ ?_ ?_
  · constructor
    intro B v j i g h
    have y : Bit v fun x => b (j x) ((pins (s (j x))).owner (i x)) :=
      m.call j _ g ((pinsT t).own.call j i g h)
    exact mirrorT y (left (pairT (c:=fun x => c (j x)) (y:=i) (u.via j g) (t.via j g) h))
  · constructor
    intro B v j i g h
    exact right (pairT (c:=fun x => c (j x)) (y:=i) (u.via j g) (t.via j g) h)
  constructor
  intro B v j i g h
  exact axisT (c:=fun x => c (j x)) (y:=i) (u.via j g) h

def reversedValid {s : Folio} (b : Reversal s) (c : Projection s) (task : Prop) :=
  ∃ d, (flipped b).PricedData task c.bits (reflected b c) c.turned c.axis d

theorem reverse_ok {s : Folio} {b : Reversal s} {c : Projection s} {task : Prop}
    (g : reversedValid b c task) :
    (reverseTable b c).Describes task (Cap.Pins.finalBits c.bits (measured s)) ∧
      (reverseTable b c).Small (measured s) := by
  obtain ⟨d,h⟩ := g
  exact Scan.fabricate_ok (rank s) s.req.job.strutIndex h (capacity s)

abbrev ReverseInput (k : Bool) := Σ x : Word, Reversal (source k x) × Projection (source k x)

def reverseRows (k : Bool) (r : ReverseInput k) :=
  pairWords r.1 (pairWords (reversals r.2.1) (projectionRows r.2.2))

theorem reverseInputT (k : Bool) :
    Fast (reverseRows k) fun r => Binary.table (reverseTable r.2.1 r.2.2) := by
  have u := Fast.self (reverseRows k)
  exact reverseT (s:=fun r : ReverseInput k => source k r.1) (b:=fun r => r.2.1) (c:=fun r => r.2.2)
    ((sourceT k).via Sigma.fst (left u)) (readReversals (left (right u))) (right (right u))

theorem reverseMachine (k : Bool) :
    ∃ (M : Machine) (d j : ℕ), ∀ y : Word, ∃ t tape,
      t ≤ powerBound d j y.length ∧ runInput M t y = some (true,tape) ∧
      ∀ x (b : Reversal (source k x)) (c : Projection (source k x)),
        y = pairWords x (pairWords (reversals b) (projectionRows c)) →
        tape.output = Binary.table (reverseTable b c) ∧
        (reversedValid b c (problem x) → (reverseTable b c).Describes (problem x)
          (Cap.Pins.finalBits c.bits (measured (source k x))) ∧
          (reverseTable b c).Small (measured (source k x))) := by
  obtain ⟨M,d,j,h⟩ := singleTape (reverseInputT k)
  refine ⟨M,d,j,fun y => ?_⟩
  obtain ⟨t,u,v,l,e⟩ := h y
  exact ⟨t,u,v,l,fun x b c q => ⟨e ⟨x,b,c⟩ q,fun a => reverse_ok a⟩⟩


end VertexDecision.Universal.WideTime
