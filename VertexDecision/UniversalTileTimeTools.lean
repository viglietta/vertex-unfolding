import VertexDecision.UniversalTileTimeTines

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

theorem pinT (hu : Zval w u) (q : Point w p) (t : Small w c) (r : Point w x) :
    ReadPoint w fun i => pin (u i) (p i) (c i) (x i) := by
  have k := mulQ hu hu
  have f := mulQ (constant 20000000000000000000) (mulQ k k)
  have b := t.post fun q => xy (pivot q)
  exact (addQ (subQ (left b) (mulQ (constant 2) q.fst)) (divQ r.fst f)).pair
    (addQ (subQ (right b) (mulQ (constant 2) q.snd)) (divQ r.snd f))

theorem toolT (d : Ready w h Q) (s : Senses w a) (q : Fast w fun i => blockName (z i)) :
    Small w fun i => tool (a i) (z i) := by
  refine (Small.branch (simpleT d q) ((maskT d s q).map Sum.inl)
    ((presentT d q).map fun t => Sum.inr (stem t))).change fun i => ?_
  simp only [tool,decide_eq_true_eq]

theorem rimT (d : Ready w h Q) (s : Senses w a) (q : Fast w fun i => blockName (z i))
    (l : Qval w L) :
    Fast w fun i => UniversalRun.outline (plate (L i) (tool (a i) (z i))) :=
  plateT l (toolT d s q)

theorem postT (d : Ready w h Q) (s : Senses w a) (q : Fast w fun i => blockName (z i))
    (hu : Zval w u) (r : Fast w fun i => pointCode (x i)) :
    ReadPoint w fun i => pin (u i) (Block.cell (z i)) (tool (a i) (z i)) (x i) :=
  pinT hu (centerT q) (toolT d s q) (Stamp.decode r)

end VertexDecision.Universal.TileTime
