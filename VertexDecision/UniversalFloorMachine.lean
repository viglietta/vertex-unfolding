import VertexDecision.UniversalFloorExact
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




attribute [local instance] Wide.closedInhab Wide.closedInhabPlates

def signed (x : Word) := pairWords (product x).output (reversals (chosen true x))

theorem signedT : Fast id signed := assemblyT.pair (writeChoiceT true)

theorem signedMachine :
    ∃ (M : Machine) (d j : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound d j x.length ∧ runInput M t x = some (true,tape) ∧
      tape.output = signed x ∧ (product x).agrees (Wide.assembly x) ∧
      (∀ i, chosen true x i = Wide.reverseAt x i) ∧
      (∀ i, ((Wide.assembly x).list i).length ≤ 12) ∧
      ((∃ f, (Wide.assembly x).Placed f) ↔ ∃ v, (Binary.parse x).2.eval v) ∧
      (∀ C, (Wide.assembly x).Scaled (real2 ∘ C) →
        (Wide.Strict x C ↔ ∃ v, (Binary.parse x).2.eval v)) := by
  obtain ⟨M,d,j,g⟩ := singleTape signedT
  refine ⟨M,d,j,fun x => ?_⟩
  obtain ⟨t,y,v,l,e⟩ := g x
  obtain ⟨_,_,_,fit,_⟩ := Wide.prototype x
  exact ⟨t,y,v,l,e x rfl,assembly_ok x,fun _ => rfl,Wide.small x,(Wide.tight x fit).2,
    fun _ q => (Wide.tight x q).1⟩

end VertexDecision.Universal.WideTime
