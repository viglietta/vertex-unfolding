import VertexDecision.UniversalTileTimeIncoming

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

open VertexDecision.Universal.Lattice.Time.SourceTable (grid scaleT)
abbrev Material (x : Word) := Insert (grid x).equations
variable {s : ∀ x : Word, Material x}

def supplyAt (x : Word) (t : Material x) := prepare t (sourceOrder x) (Decor.select x)

theorem supplyAtT (g : Incoming id s) : Fast id fun x => (supplyAt x (s x)).input :=
  prepareT (p:=sourceOrder) (f:=Decor.select) g scaleT Decor.Time.originalsT (fun _ => rfl)
    Stamp.jobT

theorem physicalT (g : Incoming id s) : Fast id fun x => (final x (supplyAt x (s x))).output :=
  finalT (r:=fun x => supplyAt x (s x)) (supplyAtT g)

theorem physical (x : Word) (t : Material x) (e : Precise (configured x) t) :
    (final x (supplyAt x t)).agrees (Manufacture.assembly x) :=
  final_eq x (supplyAt x t) (prepared (ample x) (configured x) t (sourceOrder x) (Decor.select x) e)

theorem physicalMachine (g : Incoming id s) (e : ∀ x, Precise (configured x) (s x)) :
    ∃ (M : Machine) (c j : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound c j x.length ∧ runInput M t x = some (true,tape) ∧
      tape.output = (final x (supplyAt x (s x))).output ∧
      (final x (supplyAt x (s x))).agrees (Manufacture.assembly x) :=
  production (r:=fun x => supplyAt x (s x)) (supplyAtT g)
    (fun x => prepared (ample x) (configured x) (s x) (sourceOrder x) (Decor.select x) (e x))

end VertexDecision.Universal.TileTime
