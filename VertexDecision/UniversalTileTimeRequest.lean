import VertexDecision.UniversalTileTimeFlags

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

theorem requestT (d : Ready w h Q) (a : Fast w fun i => railName (e i)) (b : Bool) :
    Bit w fun i => decide (request (e i) b) := by
  apply existsT (Given.pair d.nodes (Given.pair booleans (VertexMachine.Board.finite (Len.const 4))))
    (fun i y => ¬ simple (h i) y.1 ∧ Arrives y.1 y.2.2 (e i) y.2.1 ∧
      Table (present (h i) y.1) y.2.2 y.2.1 b)
  intro B v j g t y
  have D := via d j t
  have p : Fast v fun i => blockName (g i).1 := left y
  have r : Small v fun i => (g i).2.2 := Small.fin (f:=fun i => (g i).2.2) (right (right y))
  have f : Small v fun i => (g i).2.1 := Small.bit (f:=fun i => (g i).2.1) (left (right y))
  have s := bneg (simpleT D p)
  have k := arrivesT D p (a.via j t) f r
  have m := ((presentT D p).prod (r.prod f)).post fun z => [decide (Table z.1 z.2.1 z.2.2 b)]
  exact (band s (band k m)).change fun i => by simp [decide_not]

theorem setT (d : Ready w h Q) (a : Fast w fun i => railName (e i)) {b : A → Bool}
    (p : Bit w b) : Bit w fun i => set (e i) (b i) := by
  apply ((requestT d a true).branch (Fast.const [true])
    ((requestT d a false).branch (Fast.const [false]) p)).change
  intro i
  simp only [set,decide_eq_true_eq]
  split
  · rfl
  split <;> rfl

end VertexDecision.Universal.TileTime
