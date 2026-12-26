import VertexDecision.UniversalWideTimePinsTime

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

structure Projection (s : Folio) where
  planar : s.kit.Flag → P2
  turned : s.kit.Flag → P2
  axis : s.req.job.Post → P2
  bits : ℕ

def measured (s : Folio) := Fintype.card s.req.job.Post + Fintype.card s.kit.Flag + 1

theorem capacity (s : Folio) :
    Fintype.card s.req.job.Post + 3 ≤ 4 * measured s ∧
    Fintype.card s.kit.Flag + 27 ≤ 45 * measured s := by
  unfold measured
  omega

def projectionRows {s : Folio} (c : Projection s) :=
  pairWords (rep c.bits)
    (pairWords (encodeList ((Scan.order (rank s)).map fun i => pairWords (xy (c.planar i)) (xy (c.turned i))))
      (encodeList ((Scan.order s.req.job.postIndex).map fun i => xy (c.axis i))))

def record {s : Folio} (c : Projection s) := pairWords (readout s) (projectionRows c)

def table {s : Folio} (c : Projection s) :=
  Scan.fabricate (pins s) (rank s) s.req.job.strutIndex c.planar c.turned c.axis c.bits (measured s)

theorem measuredT (t : Fast w fun x => readout (s x)) : Len w fun x => measured (s x) :=
  ((postCount t).add (flagsT t).count).add (Len.const 1)

variable {c : ∀ x, Projection (s x)}

theorem pairT (u : Fast w fun x => projectionRows (c x)) (t : Fast w fun x => readout (s x))
    {y : ∀ x, (s x).kit.Flag} (v : Fast w fun x => name (s x) (y x)) :
    Fast w fun x => pairWords (xy ((c x).planar (y x))) (xy ((c x).turned (y x))) := by
  have r : Rows w (fun x => Scan.order (rank (s x)))
      (fun x i => pairWords (xy ((c x).planar i)) (xy ((c x).turned i))) := left (right u)
  have b := (flagsT t).forward (i:=y) v
  have a := Rows.pick r (fun x => Fin.cast (Scan.order_size _).symm (rank (s x) (y x))) b
  apply a.change
  intro x
  simp [Scan.order]
  change pairWords (xy ((c x).planar ((rank (s x)).symm (rank (s x) (y x)))))
    (xy ((c x).turned ((rank (s x)).symm (rank (s x) (y x))))) = _
  rw [Equiv.symm_apply_apply]

theorem axisT (u : Fast w fun x => projectionRows (c x)) {y : ∀ x, (s x).req.job.Post}
    (v : Fast w fun x => label (s x) (y x)) :
    Fast w fun x => xy ((c x).axis (y x)) := by
  have r : Rows w (fun x => Scan.order (s x).req.job.postIndex)
      (fun x i => xy ((c x).axis i)) := right (right u)
  have a := Rows.pick r
    (fun x => Fin.cast (Scan.order_size _).symm ((s x).req.job.postIndex (y x))) v
  apply a.change
  intro x
  simp [Scan.order]
  change xy ((c x).axis ((s x).req.job.postIndex.symm ((s x).req.job.postIndex (y x)))) = _
  rw [Equiv.symm_apply_apply]

end VertexDecision.Universal.WideTime
