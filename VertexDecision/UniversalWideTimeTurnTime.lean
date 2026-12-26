import VertexDecision.UniversalWideTimeTurn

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

theorem rollT {l : A → List P2} (a : Rows w l (fun _ => xy)) (ne : ∀ i, l i ≠ []) :
    Rows w (fun i => roll (l i)) (fun _ => xy) := by
  apply ((a.call secondWord_polyTime).cat ((a.call firstWord_polyTime).pair (Fast.const []))).change
  intro i
  dsimp only
  have b := ne i
  cases h : l i with
  | nil => exact (b h).elim
  | cons y ys =>
    simp only [List.map_cons,encodeList,roll,List.tail_cons,List.take_succ_cons,List.take_zero,
      List.map_append,firstWord_pair,secondWord_pair]
    exact VertexMachine.Board.concat _ [xy y]

theorem aheadT {l : A → List P2} {p : A → P2} (a : Rows w l (fun _ => xy))
    (k : Fast w fun i => xy (p i)) (e : ∀ i, p i ∈ l i) :
    Fast w fun i => xy (ahead (l i) (p i) (e i)) := by
  have f := VertexMachine.Source.index a (fun _ => Param.xyInj) p k
  have r := rollT a (fun i => List.ne_nil_of_mem (e i))
  exact Rows.pick r (fun i => ⟨(l i).idxOf (p i),by
    rw [roll_length]; exact List.idxOf_lt_length_of_mem (e i)⟩) f

theorem turnT (t : Fast w fun x => readout (s x)) {i : ∀ x, (s x).kit.Flag}
    (u : Fast w fun x => name (s x) (i x)) :
    Fast w fun x => name (s x) ((s x).kit.turn (i x)) := by
  have r := pointsT t (i:=fun x => (i x).1) (left u)
  have y := aheadT (p:=fun x => actual (s x) (i x).1 (i x).2) r (right u)
    (fun x => (inhabits (s x) (i x).1 (i x).2).choose_spec.1)
  apply ((left u).pair y).change
  intro x
  exact congrArg (fun y => pairWords (label (s x) (i x).1) (xy y))
    (successor_eq (s x) (i x).1 (i x).2)

end VertexDecision.Universal.WideTime
