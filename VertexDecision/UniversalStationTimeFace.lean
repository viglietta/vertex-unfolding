import VertexDecision.UniversalStationTimeAxes

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.StationTime
open Flare Trace Trace.Build Tilt TileTime
open VertexDecision.Array (Equation)
open Param (constant negQ)
open VertexDecision.Universal.Lattice.Time (Point)
open scoped Classical

set_option maxHeartbeats 550000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {A : Type} {w : A → Word} {u : A → ℤ} {p q : A → P2}
  {d e s L : A → ℚ} {i j : A → ℕ}


def tongue (d δ j t : ℚ) :=
  shape d δ (flat d (23/8+t+j/10) (23/8+t-j/10)) Ten.End.comparison

theorem tongue_eq (d δ j t : ℚ) (i : Fin 10) :
    real2 (tongue d δ j t i) = Ten.End.comparisonPlate d δ j t i := by
  rw [tongue,shape_eq d δ (flat_eq _ _ _)]
  simp [Ten.End.comparisonPlate]

theorem tongueT (a : Qval w d) (b : Qval w e) (j : ℚ) (t : Qval w s) (k : Fin 10) :
    ReadPoint w fun i => tongue (d i) (e i) j (s i) k := by
  have r := addQ (constant (23/8)) t
  have g := constant (w:=w) (j/10)
  exact shapeT a b (f:=fun i => flat (d i) (23/8+s i+j/10) (23/8+s i-j/10))
    (flatT a (addQ r g) (subQ r g)) Ten.End.comparison k

def face (d δ j t : ℚ) (p a b : P2) :=
  ringAt fun i => align p a b (23/8+t)
    (tongue d δ j t (PhysicalCheck.orient (real2 a) (real2 b) i))

theorem face_eq (d δ j t : ℚ) (p a b : P2) :
    (face d δ j t p a b).map real2 =
    PhysicalCheck.outline d δ j t (real2 p) (real2 a) (real2 b) := by
  apply ringAt_eq
  intro i
  rw [align_eq,tongue_eq,PhysicalCheck.frame]
  simp

theorem faceT (x : Qval w d) (y : Qval w e) (j : ℚ) (t : Qval w s)
    (o : ReadPoint w p) (a b : P2) :
    Fast w fun i => UniversalRun.outline (face (d i) (e i) j (s i) (p i) a b) := by
  unfold face
  apply ringAtT
  intro k
  exact alignT o (point a) (point b) (addQ (constant (23/8)) t)
    (tongueT x y j t (PhysicalCheck.orient (real2 a) (real2 b) k))

end VertexDecision.Universal.StationTime
