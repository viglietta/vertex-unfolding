import VertexDecision.UniversalTileTimePlate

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

open Param (constant negQ)
variable {L : A → ℚ} {p x : A → XY} {c : A → Tool}
  {a : ∀ i, Sheet (u i) (h i) (Q i) → Bool}

theorem spinT {y : A → P2} (k : Fin 4) (r : ReadPoint w y) :
    ReadPoint w fun i => spin k (y i) := by
  have b : Qval w fun i => (y i).1 := left r
  have c : Qval w fun i => (y i).2 := right r
  fin_cases k
  · exact r
  · exact (negQ c).pair b
  · exact (negQ b).pair (negQ c)
  exact c.pair (negQ b)

theorem profileT (d : Qval w L) (k : Fin 4) :
    ReadPoint w fun i => profile (L i) k := by
  fin_cases k
  · exact (constant (-9/40)).pair (addQ (constant (-7/8)) (mulQ (constant (117/80)) d))
  · exact (constant (-3/20)).pair (addQ (constant (-7/8)) (mulQ (constant (33/40)) d))
  · exact (constant 0).pair (constant (-7/8))
  exact (constant (9/40)).pair (addQ (constant (-7/8)) (mulQ (constant (99/80)) d))

theorem sideT (d : Qval w L) (b : Bool) (k : Fin 4) :
    ReadPoint w fun i => side (L i) b k := by
  cases b
  · exact profileT d k
  have p := profileT d (3-k)
  exact (negQ (left p)).pair (right p)

theorem bumpT (k : Fin 4) {y : A → P2} (r : ReadPoint w y) :
    ReadPoint w fun i => spin k (y i) - (0,-7/8) := by
  have q := spinT k r
  exact (subQ (left q) (constant 0)).pair (subQ (right q) (constant (-7/8)))

theorem sectionT (d : Qval w L) (m : Regular.Mode) (k : Fin 4) :
    Fast w fun i => UniversalRun.outline (sectionRim (L i) m k) := by
  cases m with
  | none => exact Fast.const _
  | some b =>
    have q (j : Fin 4) := bumpT k (sideT d b j)
    exact (q 0).pair ((q 1).pair ((q 2).pair ((q 3).pair (Fast.const []))))

theorem appendT {x y : A → List P2} (a : Fast w fun i => UniversalRun.outline (x i))
    (b : Fast w fun i => UniversalRun.outline (y i)) :
    Fast w fun i => UniversalRun.outline (x i ++ y i) :=
  (a.cat b).change fun i => by simp only [UniversalRun.outline,List.map_append,VertexMachine.Board.concat]

theorem regularT (l : Qval w L) (m : Regular.Mask) :
    Fast w fun i => UniversalRun.outline (regular (L i) m) := by
  have r := divQ (constant 1) (mulQ (constant 10) l)
  exact appendT (sectionT r (m 0) 0) (appendT (sectionT r (m 1) 1)
    (appendT (sectionT r (m 2) 2) (sectionT r (m 3) 3)))

end VertexDecision.Universal.TileTime
