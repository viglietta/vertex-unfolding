import VertexDecision.UniversalTileTimePrinter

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

open Decor.Time (BaseData)
open VertexDecision.Universal.Lattice.Time.SourceTable (pos scale grid scaleT)
variable {a : ∀ i : Word, Scene i → Bool} {r : ∀ i : Word, BaseData (Stamp.job i)}

def background (x : Word) (a : Scene x → Bool) (r : BaseData (Stamp.job x)) :=
  update (sourceOrder x) (Decor.select x) (Printer.span x) a r

def render (x : Word) (a : Scene x → Bool) (r : BaseData (Stamp.job x)) :=
  Stamp.template x (Decor.rankedRole (sourceOrder x) (sense a)) (background x a r)

theorem backgroundT (s : Stamp.Bits id (roles a)) (g : Fast id fun i => (r i).input) :
    Fast id fun i => (background i (a i) (r i)).input :=
  updateT (p:=sourceOrder) (f:=Decor.select) (r:=r)
    sourceReady (readRoles s) scaleT spanT Decor.Time.originalsT (fun _ => rfl) Stamp.jobT g

theorem renderT (s : Stamp.Bits id (roles a)) (g : Fast id fun i => (r i).input) :
    Fast id fun i => (render i (a i) (r i)).input :=
  Stamp.templateT (r:=fun i => background i (a i) (r i)) (sourceT s) (backgroundT s g)

theorem render_eq (x : Word) {a : Scene x → Bool}
    (s : Stations (Printer.span x) a) (r : BaseData (Stamp.job x))
    (ok : StationMatch (ample x) s (sourceOrder x) (Decor.select x) r) :
    let p := panel (ample x) s
    Stamp.Exact (Printer.supply x) (Decor.select x) (render x a r)
      (Fabric.staged x (ample x) (Decor.rankedRole (sourceOrder x) (sense a)) (p.other (sourceOrder x)))
      (Decor.unique_slots x) :=
  Stamp.template_eq x (Decor.rankedRole (sourceOrder x) (sense a))
    ((panel (ample x) s).other (sourceOrder x)) (background x a r)
    (complete (ample x) s (sourceOrder x) (Decor.select x) r ok)

theorem machine (s : Stamp.Bits id (roles a)) (g : Fast id fun i => (r i).input) :
    ∃ (M : Machine) (c k : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound c k x.length ∧ runInput M t x = some (true,tape) ∧
      tape.output = (Decor.Time.finished x (render x (a x) (r x))).output ∧
      (Decor.Time.source x).correct :=
  Decor.Time.sourcePlates (s:=fun i => render i (a i) (r i)) (renderT s g)

end VertexDecision.Universal.TileTime
