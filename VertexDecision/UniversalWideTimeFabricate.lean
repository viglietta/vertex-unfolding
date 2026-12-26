import VertexDecision.UniversalWideTimeProjection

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

variable {c : ∀ x, Projection (s x)}

theorem tableT (t : Fast w fun x => readout (s x)) (u : Fast w fun x => projectionRows (c x)) :
    Fast w fun x => Binary.table (table (c x)) := by
  refine (pinsT t).fabricateT (C:=fun x => (c x).planar) (M:=fun x => (c x).turned)
    (F:=fun x => (c x).axis) (left u) (measuredT t) ?_ ?_ ?_
  · constructor
    intro B v j i g h
    exact left (pairT (c:=fun x => c (j x)) (y:=i) (u.via j g) (t.via j g) h)
  · constructor
    intro B v j i g h
    exact right (pairT (c:=fun x => c (j x)) (y:=i) (u.via j g) (t.via j g) h)
  constructor
  intro B v j i g h
  exact axisT (c:=fun x => c (j x)) (y:=i) (u.via j g) h

def valid {s : Folio} (c : Projection s) (task : Prop) :=
  ∃ d, (pins s).PricedData task c.bits c.planar c.turned c.axis d

theorem table_ok {s : Folio} {c : Projection s} {task : Prop} (g : valid c task) :
    (table c).Describes task (Cap.Pins.finalBits c.bits (measured s)) ∧ (table c).Small (measured s) := by
  obtain ⟨d,h⟩ := g
  exact Scan.fabricate_ok (rank s) s.req.job.strutIndex h (capacity s)

abbrev Exchange := Σ s : Folio, Projection s

theorem printT : Fast (fun r : Exchange => record r.2) (fun r => Binary.table (table r.2)) :=
  tableT (s:=Sigma.fst) (c:=Sigma.snd)
    (left (Fast.self (fun r : Exchange => record r.2)))
    (right (Fast.self (fun r : Exchange => record r.2)))

theorem printMachine :
    ∃ (M : Machine) (d j : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound d j x.length ∧ runInput M t x = some (true,tape) ∧
      ∀ {s : Folio} (c : Projection s), x = record c →
        tape.output = Binary.table (table c) ∧
        ∀ task, valid c task → (table c).Describes task (Cap.Pins.finalBits c.bits (measured s)) ∧
          (table c).Small (measured s) := by
  obtain ⟨M,d,j,h⟩ := singleTape printT
  refine ⟨M,d,j,fun x => ?_⟩
  obtain ⟨t,y,v,l,e⟩ := h x
  exact ⟨t,y,v,l,fun c q => ⟨e ⟨_,c⟩ q,fun _ f => table_ok f⟩⟩

end VertexDecision.Universal.WideTime
