import VertexMachine.Fabricate
import VertexMachine.Upper
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

open Trace.Build Scan Param
open scoped Classical
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 2000000

theorem lower_machine {d : Constants} (ok : Trace.Build.Ready d) :
    PolyTime (Binary.lower d) := by
  have t := Board.pinsT Source.generateT
  have c := coordinatesMachine d
  have z := t.fabricateT (Len.const d.bits) (areaT Source.inputLengthT) c.1 c.2.1 c.2.2
  obtain ⟨f,p,e⟩ := z
  refine polyTime_congr (f:=f) (fun x => ?_) p
  have h := assembled_ok (flagId _) (armId _) (ok (Binary.parse x).2) (count_by_length _)
  dsimp only [Binary.lower,Trace.Build.run]
  rw [(front_ok _ d).1,h.1]
  exact e x

theorem forward_machine :
    ∃ f : Word → Word, PolyTime f ∧ ∀ x,
      Binary.restricted (f x) ∧ (Binary.sat x ↔ Binary.unfolds (f x)) ∧
      (Binary.sat x ↔ Binary.hasNoncrossing (f x)) := by
  obtain ⟨d,h⟩ := Trace.Build.ready
  refine ⟨Binary.lower d,lower_machine h,fun x => ?_⟩
  have r := Binary.lower_ok h.correct x
  exact ⟨r.1,r.2.1,Binary.lower_opens h x⟩


end
end VertexMachine
