import VertexDecision.UniversalWideTimePanel
import VertexMachine.Fabricate
import VertexMachine.BoardPins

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



open Lock.Plate (Corner)

structure Folio where
  req : Request
  kit : Kit req.job.Post req.job.Strut
  ok : req.agrees kit
  start : req.job.Post

instance postNonempty (s : Folio) : Nonempty s.req.job.Post := ⟨s.start⟩

def label (s : Folio) (x : s.req.job.Post) := VertexMachine.key (s.req.job.postIndex x)
def joint (s : Folio) (x : s.req.job.Strut) := VertexMachine.key (s.req.job.strutIndex x)
def points (s : Folio) (x : s.req.job.Post) := s.req.base.plate s.req.span x

theorem label_inj (s : Folio) : Function.Injective (label s) :=
  VertexMachine.Source.key_inj.comp s.req.job.postIndex.injective

theorem joint_inj (s : Folio) : Function.Injective (joint s) :=
  VertexMachine.Source.key_inj.comp s.req.job.strutIndex.injective

theorem inhabits (s : Folio) (x : s.req.job.Post) (y : Corner (s.kit.list x)) :
    ∃ p, p ∈ points s x ∧ real2 p = y.val := by
  apply List.mem_map.mp
  rw [points,s.ok.2.1]
  exact y.property

def actual (s : Folio) (x : s.req.job.Post) (p : Corner (s.kit.list x)) : P2 :=
  (inhabits s x p).choose

theorem actual_eq (s : Folio) (x : s.req.job.Post) (p : Corner (s.kit.list x)) :
    real2 (actual s x p) = p.val := (inhabits s x p).choose_spec.2

theorem real_inj : Function.Injective real2 := by
  intro x y k
  exact Prod.ext (by simpa [real2] using congrArg Prod.fst k)
    (by simpa [real2] using congrArg Prod.snd k)

def name (s : Folio) (i : s.kit.Flag) := pairWords (label s i.1) (xy (actual s i.1 i.2))

theorem name_inj (s : Folio) : Function.Injective (name s) := by
  apply VertexMachine.Board.sigma_inj (c:=label s)
    (z:=fun x y => xy (actual s x y)) (label_inj s)
  intro x y z eq
  exact Subtype.ext ((actual_eq s x y).symm.trans
    ((congrArg real2 (Param.xyInj eq)).trans (actual_eq s x z)))

def pages (s : Folio) : Listing s.req.job.Post :=
  ⟨Scan.order s.req.job.postIndex,Scan.order_all _⟩

def catalog (s : Folio) : Listing s.kit.Flag :=
  (pages s).sigma fun i => Build.cornersAt (s.kit.list i)

def rank (s : Folio) := (catalog s).names

theorem actual_rows (s : Folio) (i : s.req.job.Post) :
    ((Build.cornersAt (s.kit.list i)).data.map (actual s i)) = points s i := by
  apply List.map_injective_iff.mpr real_inj
  rw [List.map_map]
  simp only [Function.comp_def,actual_eq,Build.cornersAt,points,s.ok.2.1]
  exact (List.attach_map_val (f:=id) (l:=s.kit.list i)).trans (by simp)

end VertexDecision.Universal.WideTime
