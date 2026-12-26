import VertexDecision.UniversalTileTimeBeam

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.TileTime
open Flare Trace Trace.Build Tilt Fabric Distance
open VertexDecision.Array (Equation)

set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Regular (simple Arrives socket other reaches cell edge)
open Wire (Sheet route)
open Printer
open VertexDecision.Universal.Lattice.Time (Point)
open scoped Classical

variable {A B : Type} {w : A → Word} {v : B → Word} {u : A → ℤ}
  {h : ∀ i, 0 < u i} {n m : A → ℕ} {Q : ∀ i, Fin (m i) → Equation (Fin (n i))}
  {z : ∀ i, Distance.Block (Q i)} {e : ∀ i, Rail (u i) (h i) (Q i)}

open Decor.Time (BaseData finished)
variable {r : ∀ x : Word, BaseData (Stamp.job x)}

def final (x : Word) (r : BaseData (Stamp.job x)) := finished x (render x (loaded x) r)

def onStations (x : Word) (r : BaseData (Stamp.job x)) :=
  StationMatch (ample x) (configured x) (sourceOrder x) (Decor.select x) r

theorem finalT (g : Fast id fun x => (r x).input) : Fast id fun x => (final x (r x)).output :=
  Decor.Time.finishedT (s:=fun x => render x (loaded x) (r x)) (renderT loadedT g)

theorem final_eq (x : Word) (r : BaseData (Stamp.job x)) (k : onStations x r) :
    (final x r).agrees (Manufacture.assembly x) := by
  unfold Manufacture.assembly
  rw [← configured_eq]
  exact agrees x (configured x) r k

theorem production (g : Fast id fun x => (r x).input) (k : ∀ x, onStations x (r x)) :
    ∃ (M : Machine) (c j : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound c j x.length ∧ runInput M t x = some (true,tape) ∧
      tape.output = (final x (r x)).output ∧ (final x (r x)).agrees (Manufacture.assembly x) := by
  obtain ⟨M,c,j,b⟩ := singleTape (finalT g)
  refine ⟨M,c,j,fun x => ?_⟩
  obtain ⟨t,y,v,l,e⟩ := b x
  exact ⟨t,y,v,l,e x rfl,final_eq x (r x) (k x)⟩

end VertexDecision.Universal.TileTime
