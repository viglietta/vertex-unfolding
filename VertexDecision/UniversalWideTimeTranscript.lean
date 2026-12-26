import VertexDecision.UniversalWideTimeCarve
import VertexDecision.UniversalWideTimeWidth

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.Param VertexDecision.Scan
noncomputable section
namespace VertexDecision.Universal.WideTime
open Cap Cap.Plates
open VertexMachine.Param.PinsTime (side tok)
open VertexMachine.Board (prod)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Cap Cap.Outline Cap.Pins Flare DiskSection
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1100000
variable {U K R : Type} [Fintype R] [Fintype U] [Fintype K]
    {A : Pins U K R} {sel : Nonroot A.strip.root → Fin 3}


attribute [local instance] Scan.diskDE Scan.edgeDE
attribute [local instance 2000] Scan.ordWalls Scan.ordDisks
open Cap.Patch

def transcript [DecidableEq U] [DecidableEq K] [DecidableEq R] (A : Pins U K R)
    (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K))
    (C M : R → Tilt.P2) (F : U → Tilt.P2) (n b : ℕ) :=
  let sel := Redrawn.Scan.marks A r k
  let d := Redrawn.Scan.printed A r k C M F n b
  let o := (Redrawn.Scan.roof A r k C M F n b sel).order
  stage d (cuts A.strip A.sideLabel sel o d.printer.order)
    (coreVertices A (Scan.order k) (order_all k) r sel).data

end

end VertexDecision.Universal.WideTime
