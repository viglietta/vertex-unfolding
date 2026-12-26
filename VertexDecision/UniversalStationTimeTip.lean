import VertexDecision.UniversalStationTimeFront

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


def leaf (d : ℚ) : Fin 7 → P2
  | 0 => profile (d/10) 0
  | 1 => profile (d/10) 1
  | 2 => profile (d/10) 2
  | 3 => profile (d/10) 3
  | 4 => (21/25,0)
  | 5 => (0,21/25)
  | 6 => (-21/25,0)

theorem leaf_eq (d : ℚ) (i : Fin 7) :
    real2 (leaf d i) = PhysicalHinge.leaf d i := by
  fin_cases i <;> simp [leaf,PhysicalHinge.leaf,profile_eq] <;> simp [real2]

theorem leafT (a : Qval w d) (k : Fin 7) : ReadPoint w fun i => leaf (d i) k := by
  have h := divQ a (constant 10)
  fin_cases k
  · exact profileT h 0
  · exact profileT h 1
  · exact profileT h 2
  · exact profileT h 3
  · exact point (21/25,0)
  · exact point (0,21/25)
  exact point (-21/25,0)

def tether (d δ : ℚ) :=
  front d (1/2,23/8-δ-δ/20) (0,23/8-δ) (-1/2,23/8-δ-δ/20)

theorem tether_eq (d δ : ℚ) (i : Fin 7) :
    real2 (tether d δ i) = Ten.End.tether d δ i := by
  rw [tether,Ten.End.tether,front_eq]
  simp [real2]

theorem tetherT (a : Qval w d) (b : Qval w e) (k : Fin 7) :
    ReadPoint w fun i => tether (d i) (e i) k := by
  have c := subQ (constant (23/8)) b
  have r := subQ c (divQ b (constant 20))
  have m : ReadPoint w (fun i => (0,23/8-e i)) := (constant 0).pair c
  have l : ReadPoint w (fun i => (1/2,23/8-e i-e i/20)) := (constant (1/2)).pair r
  have p : ReadPoint w (fun i => (-1/2,23/8-e i-e i/20)) := (constant (-1/2)).pair r
  exact frontT a l m p k

def tip (d δ : ℚ) := shape d δ (tether d δ) Ten.End.pointed

theorem tip_eq (d δ : ℚ) (i : Fin 9) :
    real2 (tip d δ i) = Ten.Contact.tipPlate d δ i :=
  shape_eq d δ (tether_eq d δ) _ i

theorem tipT (a : Qval w d) (b : Qval w e) (k : Fin 9) :
    ReadPoint w fun i => tip (d i) (e i) k :=
  shapeT a b (f:=fun i => tether (d i) (e i)) (tetherT a b) _ k

end VertexDecision.Universal.StationTime
