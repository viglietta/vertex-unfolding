import VertexDecision.UniversalCompactPrint
import VertexDecision.UniversalProngTile
import VertexDecision.UniversalTileTimePrinter

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.Prong.Time
open Flare Trace Trace.Build Tilt Fabric Distance
open VertexDecision.Array (Equation)

set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Regular (simple Arrives socket other reaches cell edge)
open Wire (Sheet route)
open Printer
open TileTime (Tool lookup lookup_cell lookup_station cellT maskT Senses via carriedVia
  blockName plate plateT centerT pinT Stations work namedT mainT)
open VertexDecision.Universal.Lattice.Time (Point)
open scoped Classical

variable {A B : Type} {w : A → Word} {v : B → Word} {u : A → ℤ}
  {h : ∀ i, 0 < u i} {n m : A → ℕ} {Q : ∀ i, Fin (m i) → Equation (Fin (n i))}
  {z : ∀ i, Distance.Block (Q i)} {e : ∀ i, Rail (u i) (h i) (Q i)}


variable {L : A → ℚ} {p x : A → XY} {c : A → Tool}
  {a : ∀ i, Sheet (u i) (h i) (Q i) → Bool}

section
variable {m n : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u} {L : ℚ}

def tool (a : Sheet u h Q → Bool) (z : Distance.Block Q) : Tool := .inl (Regular.mask a z)

theorem plate_eq (a : Sheet u h Q → Bool) (big : 40000 ≤ L) (z : Distance.Block Q) :
    (Compact.plate L (Regular.mask a z)).map real2 = (tile a big z).rim := Compact.plate_eq _ _

theorem post_eq (a : Sheet u h Q → Bool) (big : 40000 ≤ L) (z : Distance.Block Q) (x : XY) :
    real2 (TileTime.pin u (Block.cell z) (tool a z) x) =
      atCorner (tile a big z).origin (Lattice.unit u)⁻¹ x := by
  rw [TileTime.pin_eq]
  change atCorner (real2 (TileTime.pivot (.inl (Regular.mask a z))) - Trace.center (Block.cell z)) _ _ =
    atCorner (Regular.offset (Block.cell z)) _ _
  norm_num [Regular.offset,Regular.pin,TileTime.pivot,real2]

def shape (a : Sheet u h Q → Bool) (L : ℚ) (k : Sheet u h Q) (r : List P2) :=
  (lookup k).elim r fun z => Compact.plate L (Regular.mask a z)

def port (a : Sheet u h Q → Bool) (k : Sheet u h Q) (x : XY) (r : P2) :=
  (lookup k).elim r fun z => TileTime.pin u (Block.cell z) (tool a z) x

end

theorem toolT (d : TileTime.Ready w h Q) (s : Senses w a) (q : Fast w fun i => blockName (z i)) :
    Small w fun i => tool (a i) (z i) := (maskT d s q).map Sum.inl

theorem rimT (d : TileTime.Ready w h Q) (s : Senses w a) (q : Fast w fun i => blockName (z i))
    (l : Qval w L) :
    Fast w fun i => UniversalRun.outline (Compact.plate (L i) (Regular.mask (a i) (z i))) :=
  Compact.plateT l (maskT d s q)

theorem postT (d : TileTime.Ready w h Q) (s : Senses w a) (q : Fast w fun i => blockName (z i))
    (hu : Zval w u) (r : Fast w fun i => pointCode (x i)) :
    ReadPoint w fun i => TileTime.pin (u i) (Block.cell (z i)) (tool (a i) (z i)) (x i) :=
  pinT hu (centerT q) (toolT d s q) (Stamp.decode r)

variable {k : ∀ i, Sheet (u i) (h i) (Q i)}

theorem shapeT (d : TileTime.Ready w h Q) (s : Senses w a) (l : Qval w L)
    (b : Fast w fun i => Printer.name (k i)) {r : A → List P2}
    (m : Fast w fun i => UniversalRun.outline (r i)) :
    Fast w fun i => UniversalRun.outline (shape (a i) (L i) (k i) (r i)) :=
  Print.findCode d.nodes
    (p:=fun i y => decide (Printer.name (cell (h i) y) = Printer.name (k i)))
    (out:=fun i y => UniversalRun.outline (y.elim (r i) fun z => Compact.plate (L i) (Regular.mask (a i) z)))
    (fun j _ t q => (cellT (fun i => h (j i)) q).eq (b.via j t)) m
    (fun j _ t q => rimT (via d j t) (carriedVia s j t) q (l.via j t))

theorem portT (d : TileTime.Ready w h Q) (s : Senses w a) (hu : Zval w u)
    (b : Fast w fun i => Printer.name (k i)) (y : Fast w fun i => pointCode (x i))
    {r : A → P2} (m : ReadPoint w r) :
    ReadPoint w fun i => port (a i) (k i) (x i) (r i) :=
  Print.findCode d.nodes
    (p:=fun i y => decide (Printer.name (cell (h i) y) = Printer.name (k i)))
    (out:=fun i v => xy (v.elim (r i) fun z => TileTime.pin (u i) (Block.cell z) (tool (a i) z) (x i)))
    (fun j _ t q => (cellT (fun i => h (j i)) q).eq (b.via j t)) m
    (fun j _ t q => postT (via d j t) (carriedVia s j t) q (hu.via j t) (y.via j t))


end VertexDecision.Universal.Prong.Time

