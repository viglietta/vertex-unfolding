import VertexDecision.UniversalWideTimeRootTime
import VertexDecision.UniversalWideTimeMachine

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

theorem pinsT (t : Fast w fun x => readout (s x)) :
    PinsTime w (fun x => label (s x)) (fun x => joint (s x)) (fun x => name (s x))
      (fun x => pins (s x)) (fun x => rank (s x)) (fun x => (s x).req.job.strutIndex) := by
  refine ⟨flagsT t,armsT t,fun x => label_inj _,postCount t,rootT t,?_,?_,?_,?_⟩
  · constructor
    intro B v j i _ u
    exact left u
  · constructor
    intro B v j i g u
    exact turnT (s:=fun x => s (j x)) (i:=i) (t.via j g) u
  · constructor
    intro B v j i g u
    exact (jointsT (s:=fun x => s (j x)) (i:=i) (t.via j g) u).1
  constructor
  intro B v j i g u
  exact (jointsT (s:=fun x => s (j x)) (i:=i) (t.via j g) u).2

def wide (x : Word) : Folio where
  req := product x
  kit := Wide.assembly x
  ok := assembly_ok x
  start := .inl (Printer.reaches x).choose

def narrow (x : Word) : Folio where
  req := TileTime.product StationTime.recipe x
  kit := Manufacture.assembly x
  ok := StationTime.assembly_ok x
  start := .inl (Printer.reaches x).choose

def source (b : Bool) (x : Word) := if b then wide x else narrow x

theorem sourceT (b : Bool) : Fast id fun x => readout (source b x) := by
  cases b
  · exact StationTime.assemblyT
  exact assemblyT

theorem both (b : Bool) :
    PinsTime id (fun x => label (source b x)) (fun x => joint (source b x))
      (fun x => name (source b x)) (fun x => pins (source b x)) (fun x => rank (source b x))
      (fun x => (source b x).req.job.strutIndex) :=
  pinsT (sourceT b)

end VertexDecision.Universal.WideTime
