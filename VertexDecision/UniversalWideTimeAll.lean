import VertexDecision.UniversalWideTimeImprint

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

theorem imprintT (k : Bool) :
    PinsTime id (fun x => label (source k x)) (fun x => joint (source k x))
      (fun x => name (source k x)) (fun x => flipped (chosen k x))
      (fun x => rank (source k x)) (fun x => (source k x).req.job.strutIndex) :=
  flippedT (sourceT k) (chosenT k)

theorem selectedTransfer (x : Word) :
    ∃ t : Transfer, HEq t.mirror (chosen true x) ∧
      represents (source true x) 12 (problem x) t :=
  wideTransfer x (chosen true x)

theorem imprintInputT (k : Bool) :
    Fast (supplyRows k) fun r => Binary.table (reverseTable (chosen k r.1) r.2) := by
  have u := Fast.self (supplyRows k)
  exact reverseT (s:=fun r : Input k => source k r.1) (b:=fun r => chosen k r.1) (c:=Sigma.snd)
    ((sourceT k).via Sigma.fst (left u)) ((chosenT k).via Sigma.fst (left u)) (right u)

theorem imprintMachine (k : Bool) :
    ∃ (M : Machine) (d j : ℕ), ∀ y : Word, ∃ t tape,
      t ≤ powerBound d j y.length ∧ runInput M t y = some (true,tape) ∧
      ∀ x (c : Projection (source k x)), y = pairWords x (projectionRows c) →
        let b := chosen k x
        tape.output = Binary.table (reverseTable b c) ∧
        (reversedValid b c (problem x) → (reverseTable b c).Describes (problem x)
          (Cap.Pins.finalBits c.bits (measured (source k x))) ∧
          (reverseTable b c).Small (measured (source k x))) := by
  obtain ⟨M,d,j,h⟩ := singleTape (imprintInputT k)
  refine ⟨M,d,j,fun y => ?_⟩
  obtain ⟨t,u,v,l,e⟩ := h y
  exact ⟨t,u,v,l,fun x c q => ⟨e ⟨x,c⟩ q,fun a => reverse_ok a⟩⟩

theorem imprintReady (k : Bool) (c : ∀ x, Projection (source k x))
    (ok : ∀ x, reversedValid (chosen k x) (c x) (problem x))
    (run : Fast id fun x => projectionRows (c x)) :
    ∃ (M : Machine) (d j : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound d j x.length ∧ runInput M t x = some (true,tape) ∧
      let y := reverseTable (chosen k x) (c x)
      tape.output = Binary.table y ∧
      y.Describes (problem x) (Cap.Pins.finalBits (c x).bits (measured (source k x))) ∧
      y.Small (measured (source k x)) := by
  obtain ⟨M,d,j,h⟩ := singleTape (reverseT (c:=c) (sourceT k) (chosenT k) run)
  refine ⟨M,d,j,fun x => ?_⟩
  obtain ⟨t,u,v,l,e⟩ := h x
  exact ⟨t,u,v,l,e x rfl,reverse_ok (ok x)⟩


end VertexDecision.Universal.WideTime
