import VertexDecision.UniversalWideTimeFolio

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

def readout (s : Folio) := s.req.output

theorem faceRows (t : Fast w fun x => readout (s x)) :
    Rows w (fun x => List.finRange (Fintype.card (s x).req.job.Post))
      (fun x => (s x).req.base.faceEntry (s x).req.span) := left t

theorem edgeRows (t : Fast w fun x => readout (s x)) :
    Rows w (fun x => List.finRange (Fintype.card (s x).req.job.Strut))
      (fun x => (s x).req.base.edgeEntry (s x).req.span) := right t

theorem postCount (t : Fast w fun x => readout (s x)) :
    Len w fun x => Fintype.card (s x).req.job.Post :=
  changeNat (Rows.size (faceRows t)) fun _ => List.length_finRange

theorem strutCount (t : Fast w fun x => readout (s x)) :
    Len w fun x => Fintype.card (s x).req.job.Strut :=
  changeNat (Rows.size (edgeRows t)) fun _ => List.length_finRange

theorem pagesT (t : Fast w fun x => readout (s x)) :
    Given w (fun x => pages (s x)) (fun x => label (s x)) := by
  apply (VertexMachine.enum (postCount t)).change
  intro x
  simp only [pages,Scan.order,List.map_map,Function.comp_def,label,Equiv.apply_symm_apply]

theorem armsT (t : Fast w fun x => readout (s x)) :
    Names w (fun x => joint (s x)) (fun x => (s x).req.job.strutIndex) := by
  refine ⟨fun x => joint_inj _,?_⟩
  apply (VertexMachine.enum (strutCount t)).change
  intro x
  simp only [Scan.order,List.map_map,Function.comp_def,joint,Equiv.apply_symm_apply]

theorem pointsT (t : Fast w fun x => readout (s x))
    {i : ∀ x, (s x).req.job.Post} (u : Fast w fun x => label (s x) (i x)) :
    Rows w (fun x => points (s x) (i x)) (fun _ => xy) := by
  have h := Decor.Time.pickT (i:=fun x => (s x).req.job.postIndex (i x)) (faceRows t) u
  apply (right h).change
  intro x
  simp only [points,Equiv.symm_apply_apply,UniversalRun.outline]

theorem catalogT (t : Fast w fun x => readout (s x)) :
    Given w (fun x => catalog (s x)) (fun x => name (s x)) := by
  apply Given.sigmaRows (ts:=fun x i => Build.cornersAt ((s x).kit.list i))
    (e:=fun x i j => xy (actual (s x) i j)) (pagesT t)
  intro B v j i h u
  apply (pointsT (s:=fun x => s (j x)) (i:=i) (t.via j h) u).change
  intro x
  dsimp only
  rw [← actual_rows,List.map_map]
  rfl

theorem flagsT (t : Fast w fun x => readout (s x)) :
    Names w (fun x => name (s x)) (fun x => rank (s x)) :=
  named (catalogT t) fun _ => name_inj _

end VertexDecision.Universal.WideTime
