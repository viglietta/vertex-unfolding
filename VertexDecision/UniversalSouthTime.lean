import VertexDecision.UniversalFloorMachine
import VertexDecision.UniversalSouthWalls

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

set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false




attribute [local instance] Wide.closedInhab Wide.closedInhabPlates


open VertexMachine.Param (Names named Maps PinsTime)
open Lattice.Time.SourceTable (grid)

def indexSouth (x : Word) := South.start (pos x) (grid x).equations

theorem at_south : Fast id (fun x => (sourceOrder x).name (indexSouth x)) := by
  let t := Printer.name (South.start (by decide : (0:ℤ) < 1)
    (fun i : Fin 0 => (Fin.elim0 i : Equation (Fin 0))))
  have b {m n : ℕ} {u : ℤ} (h : 0 < u) (Q : Fin m → Equation (Fin n)) :
      t = Printer.name (South.start h Q) := by rfl
  exact (Fast.const t).change (fun x => b (pos x) (grid x).equations)

theorem addressT {A : Type} {w : A → Word} {F : A → Type} [∀ x, Fintype (F x)]
    [∀ x, DecidableEq (F x)] {D : ∀ x, Board (F x)} {p : ∀ x, PrintOrder (D x)}
    (h : Fast w fun x => (p x).output) (i : ∀ x, F x)
    (v : Fast w fun x => (p x).name (i x)) :
    Fast w fun x => VertexMachine.key ((p x).rank (i x)) :=
  VertexMachine.Source.index (Printer.idsT h) (fun x => (p x).inj) i v

theorem indexT : Fast id (fun x => VertexMachine.key ((sourceOrder x).rank (indexSouth x))) :=
  addressT (p:=sourceOrder) Decor.Time.originalsT indexSouth at_south

theorem postAt {n m : ℕ} {Q : Fin m → Equation (Fin n)}
    {u : ℤ} {h : 0 < u} (p : PrintOrder (Wire.route u h Q).board)
    (f : Weld p.data.D → Bool) :
    [false] ++ VertexMachine.key (p.rank (South.start h Q)) =
      Job.postName ⟨p.data,p.data.height,f⟩ (Wide.rankSouth p) := rfl

theorem southernT : Fast id (fun x => label (source true x) (Wide.southern x)) := by
  have b : Fast id (fun x => (Stamp.job x).postName (Wide.southern x)) :=
    ((Fast.const [false]).cat indexT).change fun x => postAt (sourceOrder x) (Decor.select x)
  exact (Decor.Time.postsT Stamp.jobT).forward (i:=Wide.southern) b

theorem endT : Fast id (fun x => name (source true x) (Wide.edge x).second) := by
  apply (southernT.pair (Fast.const (xy (7/8,7/8)))).change
  intro x
  unfold name
  refine congrArg (pairWords (label (source true x) (Wide.southern x))) (congrArg xy ?_)
  apply real_inj
  rw [actual_eq]
  change real2 (7/8,7/8) = South.jump
  norm_num [real2,South.jump]

theorem resetsT {A : Type} {w : A → Word} {s : A → Folio}
    (t : Fast w fun x => readout (s x)) {b : ∀ x, Reversal (s x)}
    (m : Maps w (fun x => label (s x)) (fun _ => bitrow) b)
    (o : ∀ x, (s x).kit.Flag) (f : ∀ x i, ((s x).kit.pins.reorient (b x)).pin i ≠ o x)
    (v : Fast w fun x => name (s x) (o x)) :
    PinsTime w (fun x => label (s x)) (fun x => joint (s x)) (fun x => name (s x))
      (fun x => ((s x).kit.pins.reorient (b x)).withRoot (o x) (f x)) (fun x => rank (s x))
      (fun x => (s x).req.job.strutIndex) := by
  have z := orientTime (pinsT t) m
  exact ⟨z.flags,z.arms,z.panels,z.count,v,z.own,z.along,z.first,z.last⟩

theorem uprightT :
    PinsTime id (fun x => label (source true x)) (fun x => joint (source true x))
      (fun x => name (source true x)) Wide.upright (fun x => rank (source true x))
      (fun x => (source true x).req.job.strutIndex) :=
  resetsT (sourceT true) (b:=Wide.reverseAt) (chosenT true)
    (fun x => (Wide.edge x).second) (fun x k => (Wide.reserved x k).2) endT

end VertexDecision.Universal.WideTime
