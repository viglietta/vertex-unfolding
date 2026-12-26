import VertexDecision.UniversalTileTimePanel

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

section
variable {m n : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u} {L : ℚ}

def lookup (k : Sheet u h Q) :=
  (blocks Q).data.find? fun y => decide (Printer.name (cell h y) = Printer.name k)

theorem lookup_cell (h : 0 < u) (y : Distance.Block Q) :
    lookup (cell h y) = some y := by
  unfold lookup
  cases t : List.find? _ _ with
  | none => exact (List.find?_eq_none.mp t y ((blocks Q).all y) (decide_eq_true rfl)).elim
  | some z =>
    have p : Printer.name (cell h z) = Printer.name (cell h y) :=
      by simpa using List.find?_some t
    have inj : Function.Injective (Printer.name (u:=u) (hu:=h) (Q:=Q)) :=
      sum_inj frameInj partInj
    exact congrArg some (Regular.unique h (Sum.inl.inj (inj p)))

theorem lookup_station (h : 0 < u) (p : Lattice.Parts Q) :
    lookup (.inr p : Sheet u h Q) = none := by
  apply List.find?_eq_none.mpr
  intro z _ a
  have e : Printer.name (cell h z) = Printer.name (.inr p : Sheet u h Q) :=
    of_decide_eq_true a
  cases e

def shape (a : Sheet u h Q → Bool) (L : ℚ) (k : Sheet u h Q) (r : List P2) :=
  (lookup k).elim r fun z => plate L (tool a z)

def port (a : Sheet u h Q → Bool) (k : Sheet u h Q) (x : XY) (r : P2) :=
  (lookup k).elim r fun z => pin u (Block.cell z) (tool a z) x

end

variable {k : ∀ i, Sheet (u i) (h i) (Q i)}

theorem shapeT (d : Ready w h Q) (s : Senses w a) (l : Qval w L)
    (b : Fast w fun i => Printer.name (k i)) {r : A → List P2}
    (m : Fast w fun i => UniversalRun.outline (r i)) :
    Fast w fun i => UniversalRun.outline (shape (a i) (L i) (k i) (r i)) :=
  Print.findCode d.nodes
    (p:=fun i y => decide (Printer.name (cell (h i) y) = Printer.name (k i)))
    (out:=fun i y => UniversalRun.outline (y.elim (r i) fun z => plate (L i) (tool (a i) z)))
    (fun j _ t q => (cellT (fun i => h (j i)) q).eq (b.via j t)) m
    (fun j _ t q => rimT (via d j t) (carriedVia s j t) q (l.via j t))

theorem portT (d : Ready w h Q) (s : Senses w a) (hu : Zval w u)
    (b : Fast w fun i => Printer.name (k i)) (y : Fast w fun i => pointCode (x i))
    {r : A → P2} (m : ReadPoint w r) :
    ReadPoint w fun i => port (a i) (k i) (x i) (r i) :=
  Print.findCode d.nodes
    (p:=fun i y => decide (Printer.name (cell (h i) y) = Printer.name (k i)))
    (out:=fun i v => xy (v.elim (r i) fun z => pin (u i) (Block.cell z) (tool (a i) z) (x i)))
    (fun j _ t q => (cellT (fun i => h (j i)) q).eq (b.via j t)) m
    (fun j _ t q => postT (via d j t) (carriedVia s j t) q (hu.via j t) (y.via j t))

end VertexDecision.Universal.TileTime
