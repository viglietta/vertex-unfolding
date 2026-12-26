import VertexDecision.UniversalCompactBase
import VertexDecision.UniversalTileTimePrinter

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.Compact
open Tilt (P2 real2)
open TileTime (side spin sideT spinT bumpT)
open Param (constant)

set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

def cornerQ (d : ℚ) : P2 :=
  let x := -7/8 + 559*d/(80+680*d)
  (x,x)

def pinQ : P2 := (0,-7/8)

def shapeQ (d : ℚ) : List P2 :=
  [cornerQ d,side d false 1,pinQ,side d false 3,
   spin 1 (side d false 0),spin 1 (side d false 1),spin 1 pinQ,
   spin 1 (side d false 3),spin 2 pinQ,
   spin 3 (side d true 0),spin 3 pinQ,spin 3 (side d true 2)]

def cutQ (d : ℚ) (k : Fin 4) := (shapeQ d).map fun p => spin k p - pinQ

def plate (L : ℚ) (M : Regular.Mask) :=
  (choice M).elim (TileTime.regular L M) (cutQ (1/(10*L)))

theorem shape_eq (d : ℚ) : (shapeQ d).map real2 = shape d := by
  have apexQ : real2 (cornerQ d) = apex d := by simp [real2,cornerQ,apex,rise]
  have pin_eq : real2 pinQ = Regular.pin := by simp [real2,pinQ,Regular.pin]
  simp only [shapeQ,shape,List.map_cons,List.map_nil,apexQ,TileTime.spin_eq,
    TileTime.side_eq,pin_eq]
  rfl

theorem cut_eq (d : ℚ) (k : Fin 4) : (cutQ d k).map real2 = cut d k := by
  rw [cut,← shape_eq]
  simp only [cutQ,List.map_map]
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply,Regular.move,← TileTime.spin_eq]
  simp [real2,Regular.pin,pinQ]

theorem plate_eq (L : ℚ) (M : Regular.Mask) :
    (plate L M).map real2 = rim (1/(10*(L:ℝ))) M := by
  unfold plate rim
  cases choice M with
  | none => exact TileTime.regular_eq L M
  | some k =>
    change (cutQ (1/(10*L)) k).map real2 = cut (1/(10*(L:ℝ))) k
    rw [cut_eq]
    simp

variable {A : Type} {w : A → Word} {L : A → ℚ} {M : A → Regular.Mask}

theorem cutT (d : Qval w L) (k : Fin 4) :
    Fast w fun i => UniversalRun.outline (cutQ (L i) k) := by
  have c := addQ (constant (-7/8))
    (divQ (mulQ (constant 559) d) (addQ (constant 80) (mulQ (constant 680) d)))
  have a : ReadPoint w fun i => cornerQ (L i) := c.pair c
  have p : ReadPoint w fun _ => pinQ := Fast.const _
  exact (bumpT k a).pair <|
    (bumpT k (sideT d false 1)).pair <|
    (bumpT k p).pair <|
    (bumpT k (sideT d false 3)).pair <|
    (bumpT k (spinT 1 (sideT d false 0))).pair <|
    (bumpT k (spinT 1 (sideT d false 1))).pair <|
    (bumpT k (spinT 1 p)).pair <|
    (bumpT k (spinT 1 (sideT d false 3))).pair <|
    (bumpT k (spinT 2 p)).pair <|
    (bumpT k (spinT 3 (sideT d true 0))).pair <|
    (bumpT k (spinT 3 p)).pair <|
    (bumpT k (spinT 3 (sideT d true 2))).pair (Fast.const [])

theorem plateT (l : Qval w L) (t : Small w M) :
    Fast w fun i => UniversalRun.outline (plate (L i) (M i)) := by
  apply t (fun m i => UniversalRun.outline (plate (L i) m))
  intro m
  unfold plate
  cases choice m with
  | none => exact TileTime.regularT l m
  | some k => exact cutT (divQ (constant 1) (mulQ (constant 10) l)) k

end VertexDecision.Universal.Compact
