import VertexMachine.PrintRows
import VertexDecision.Printed
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR DiskSection
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false

open Board (sum prod)
open Cap Cap.Outline Cap.Plates
namespace Print

def bit (b : Bool) : Word := [b]
def opt {T : Type} (c : T → Word) : Option T → Word
  | none => [false]
  | some t => true :: c t
def raw {T P : Type} (t : T → Word) (p : P → Word) : Raw T P → Word :=
  sum (prod key t) (sum (prod key t) (prod key (prod bit p)))
def disk {T P C : Type} (t : T → Word) (p : P → Word) (c : C → Word) :
    Disk T P C → Word :=
  sum (sum (sum (sum t p) p) (sum c (sum c c))) (sum c c)

variable {U K R : Type} (a : Pins U K R) {j : a.Tile} (sel : Nonroot j → Fin 3)
    (e : R → Word) (u : U → Word)

def belt : Belt R → Word := prod e key
def tile (i : a.Tile) := prod e key i.val
def wall (i : a.WallIndex) := belt e i.val
def bottom (i : a.Bottom) := e i.val
def ord (i : Ordinary a.WallIndex sel) := raw (tile a e) (wall a e) i.val
def unit : UnitDisk a.WallIndex sel → Word := disk (tile a e) (wall a e) (ord a sel e)
def edge : SurfaceE a.WallIndex sel → Word :=
  disk (fun i : Nonroot j => tile a e i.val) (wall a e) (ord a sel e)
def vertex : Vertex (Belt R) a.WallIndex sel → Word :=
  sum (belt e) (prod key (unit a sel e))
def core : CoreV (Belt R) a.WallIndex a.Bottom sel → Word :=
  sum (vertex a sel e) (bottom a e)
def face : CoreF U a.WallIndex sel → Word :=
  sum u (opt (edge a sel e))

theorem bitInj : Function.Injective bit := by simp [Function.Injective,bit]
theorem optInj {T : Type} {c : T → Word} (p : Function.Injective c) :
    Function.Injective (opt c) := by
  rintro (_|a) (_|b) <;> simp [opt,p.eq_iff]

open Source (sum_inj prod_inj key_inj)

theorem diskInj {T P C : Type} {t : T → Word} {p : P → Word} {c : C → Word}
    (s : Function.Injective t) (h : Function.Injective p) (r : Function.Injective c) :
    Function.Injective (disk t p c) :=
  sum_inj (sum_inj (sum_inj (sum_inj s h) h) (sum_inj r (sum_inj r r))) (sum_inj r r)

variable {e}
theorem tileInj (h : Function.Injective e) : Function.Injective (tile a e) :=
  (prod_inj h key_inj).comp Subtype.val_injective
theorem wallInj (h : Function.Injective e) : Function.Injective (wall a e) :=
  (prod_inj h key_inj).comp Subtype.val_injective
theorem ordInj (h : Function.Injective e) : Function.Injective (ord a sel e) :=
  (sum_inj (prod_inj key_inj (tileInj a h))
    (sum_inj (prod_inj key_inj (tileInj a h))
      (prod_inj key_inj (prod_inj bitInj (wallInj a h))))).comp Subtype.val_injective
theorem unitInj (h : Function.Injective e) : Function.Injective (unit a sel e) :=
  diskInj (tileInj a h) (wallInj a h) (ordInj a sel h)
theorem edgeInj (h : Function.Injective e) : Function.Injective (edge a sel e) :=
  diskInj ((tileInj a h).comp Subtype.val_injective) (wallInj a h) (ordInj a sel h)
theorem vertexInj (h : Function.Injective e) : Function.Injective (vertex a sel e) :=
  sum_inj (prod_inj h key_inj) (prod_inj key_inj (unitInj a sel h))
theorem coreInj (h : Function.Injective e) : Function.Injective (core a sel e) :=
  sum_inj (vertexInj a sel h) (h.comp Subtype.val_injective)
end Print

end
end VertexMachine
