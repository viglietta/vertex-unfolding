import VertexDecision.UniversalTileTimeRecipe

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

open VertexDecision.Universal.Lattice.Time.SourceTable (grid scale scaleT)
open VertexDecision.Universal.Lattice (Pieces)

def material (r : Recipe) (x : Word) : Material x :=
  record (grid x).equations r (scale x) (Printer.span x)

def Correct (r : Recipe) := ∀ x : Word, Precise (configured x) (material r x)

theorem materialT {r : Recipe} (g : Polynomial r) : Incoming id (material r) := by
  intro B v j p t q
  have b := pieceT g (scaleT.via j t) (spanT.via j t) (p:=p) q
  exact ⟨left b,right b⟩

def product (r : Recipe) (x : Word) := final x (supplyAt x (material r x))

theorem productT {r : Recipe} (g : Polynomial r) : Fast id fun x => (product r x).output :=
  physicalT (s:=material r) (materialT g)

theorem product_eq {r : Recipe} (k : Correct r) (x : Word) :
    (product r x).agrees (Manufacture.assembly x) :=
  physical x (material r x) (k x)

theorem print {r : Recipe} (g : Polynomial r) (k : Correct r) :
    ∃ (M : Machine) (c j : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound c j x.length ∧ runInput M t x = some (true,tape) ∧
      tape.output = (product r x).output ∧ (product r x).agrees (Manufacture.assembly x) :=
  physicalMachine (s:=material r) (materialT g) k

end VertexDecision.Universal.TileTime
