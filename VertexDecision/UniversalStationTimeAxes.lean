import VertexDecision.UniversalStationTimeHinge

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


def testRise (δ : ℚ) : Build.Test → ℚ
  | .zero | .slant => 0
  | .low => δ^2/2
  | .high => -(2*δ^2)
  | .lower => δ^2
  | .upper => -δ^2

theorem rise_eq (u : ℤ) (t : Build.Test) :
    (testRise (delta u) t : ℝ) = t.rise (Lattice.rate u ^ 4) := by
  cases t <;> simp [testRise,delta_eq,Build.Test.rise,← pow_mul]

theorem riseT (a : Qval w d) (t : Build.Test) :
    Qval w fun i => testRise (d i) t := by
  cases t
  · exact constant 0
  · exact constant 0
  · exact divQ (sqT a) (constant 2)
  · exact negQ (mulQ (constant 2) (sqT a))
  · exact sqT a
  exact negQ (sqT a)

def slope (i : Fin 8) (t : Build.Test) : ℚ :=
  if i.val < 4 then if i = 1 then -(Lattice.skew t:ℚ) else Lattice.skew t else 0

theorem slope_eq (i : Fin 8) (t : Build.Test) :
    (slope i t : ℝ) = Ten.Contact.incline i t := by
  unfold slope Ten.Contact.incline
  split_ifs <;> simp [Lattice.skew_ok]

def pair (x : XY) : P2 := (x.1,x.2)
def across (z : Slot) (i : Fin 8) := pair (if i.val < 4 then Lattice.tangent z else Lattice.north)
def alongSide (z : Slot) (i : Fin 8) := pair (Lattice.side z i)

theorem pair_eq (x : XY) : real2 (pair x) = realPt x := by simp [pair,real2,realPt]

theorem across_eq (z : Slot) (i : Fin 8) :
    real2 (across z i) = Ten.Contact.transverseAxis z i := by
  unfold across Ten.Contact.transverseAxis
  rw [pair_eq]
  split
  · exact Lattice.tangent_ok z
  exact Lattice.north_ok

theorem along_eq (z : Slot) (i : Fin 8) : real2 (alongSide z i) = inward z i := by
  rw [alongSide,pair_eq,Lattice.side_ok]

theorem axes_eq (f : Fin 6) (i j : ℕ) (k : Fin 8) :
    across (slotAt f i j) k = across (slotAt f 0 0) k ∧
    alongSide (slotAt f i j) k = alongSide (slotAt f 0 0) k := by
  fin_cases f <;> exact ⟨rfl,rfl⟩

end VertexDecision.Universal.StationTime
