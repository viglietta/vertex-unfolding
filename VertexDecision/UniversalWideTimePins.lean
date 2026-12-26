import VertexDecision.UniversalWideTimeRows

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

def corner (s : Folio) (i : s.req.job.Strut ⊕ s.req.job.Strut) :=
  pairWords (label s (s.req.job.links.endAt i)) (xy (s.req.base.pin s.req.span i))

theorem pin_eq (s : Folio) (i : s.req.job.Strut ⊕ s.req.job.Strut) :
    name s (s.kit.pin i) = corner s i := by
  have g : actual s (s.kit.graph.endAt i) ⟨s.kit.joint i,s.kit.mem i⟩ =
      s.req.base.pin s.req.span i :=
    real_inj ((actual_eq s _ _).trans (s.ok.2.2 i).symm)
  change pairWords (label s (s.kit.graph.endAt i))
    (xy (actual s (s.kit.graph.endAt i) ⟨s.kit.joint i,s.kit.mem i⟩)) = _
  rw [g,s.ok.1]
  rfl

theorem jointsT (t : Fast w fun x => readout (s x)) {i : ∀ x, (s x).req.job.Strut}
    (u : Fast w fun x => joint (s x) (i x)) :
    Fast w (fun x => name (s x) ((s x).kit.pin (.inl (i x)))) ∧
    Fast w (fun x => name (s x) ((s x).kit.pin (.inr (i x)))) := by
  have r := Decor.Time.pickT (i:=fun x => (s x).req.job.strutIndex (i x)) (edgeRows t) u
  have m : Fast w fun x =>
      pairWords
        (pairWords (Binary.number ((s x).req.job.postIndex ((s x).req.job.links.left (i x))).val)
          (Binary.number ((s x).req.job.postIndex ((s x).req.job.links.right (i x))).val))
        (pairWords (xy ((s x).req.base.pin (s x).req.span (.inl (i x))))
          (xy ((s x).req.base.pin (s x).req.span (.inr (i x))))) := by
    refine ((right (right (left r))).pair (right r)).change (fun x => ?_)
    simp only [Decor.Time.Job.numbered,Equiv.symm_apply_apply]
  have a := Decor.Time.boundedT
    (i:=fun x => (s x).req.job.postIndex ((s x).req.job.links.left (i x)))
    (postCount t) (left (left m))
  have b := Decor.Time.boundedT
    (i:=fun x => (s x).req.job.postIndex ((s x).req.job.links.right (i x)))
    (postCount t) (right (left m))
  exact ⟨(a.pair (left (right m))).change fun x => (pin_eq (s x) (.inl (i x))).symm,
    (b.pair (right (right m))).change fun x => (pin_eq (s x) (.inr (i x))).symm⟩

end VertexDecision.Universal.WideTime
