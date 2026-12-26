import VertexDecision.UniversalStationTimeShape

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


def front (d : ℚ) (a b c : P2) : Fin 7 → P2
  | 0 => (-3/4,237/400*d)
  | 1 => (-3/20,33/400*d)
  | 2 => (0,0)
  | 3 => (3/4,33/80*d)
  | 4 => a
  | 5 => b
  | 6 => c

def flat (d y z : ℚ) : Fin 6 → P2
  | 0 => (-3/4,237/400*d)
  | 1 => (-3/20,33/400*d)
  | 2 => (0,0)
  | 3 => (3/4,33/80*d)
  | 4 => (1/10,y)
  | 5 => (-1/10,z)

theorem front_eq (d : ℚ) (a b c : P2) (i : Fin 7) :
    real2 (front d a b c i) = Ten.End.front d (real2 a) (real2 b) (real2 c) i := by
  fin_cases i <;> simp [front,Ten.End.front,real2]

theorem flat_eq (d y z : ℚ) (i : Fin 6) :
    real2 (flat d y z i) = Ten.End.flat d y z i := by
  fin_cases i <;> simp [flat,Ten.End.flat,real2]

theorem frontT {r : A → P2} (h : Qval w d) (a : ReadPoint w p) (b : ReadPoint w q)
    (c : ReadPoint w r) (k : Fin 7) : ReadPoint w fun i => front (d i) (p i) (q i) (r i) k := by
  fin_cases k
  · exact (constant (-3/4)).pair (mulQ (constant (237/400)) h)
  · exact (constant (-3/20)).pair (mulQ (constant (33/400)) h)
  · exact point (0,0)
  · exact (constant (3/4)).pair (mulQ (constant (33/80)) h)
  · exact a
  · exact b
  exact c

theorem flatT (h : Qval w d) (a : Qval w e) (b : Qval w s) (k : Fin 6) :
    ReadPoint w fun i => flat (d i) (e i) (s i) k := by
  fin_cases k
  · exact (constant (-3/4)).pair (mulQ (constant (237/400)) h)
  · exact (constant (-3/20)).pair (mulQ (constant (33/400)) h)
  · exact point (0,0)
  · exact (constant (3/4)).pair (mulQ (constant (33/80)) h)
  · exact (constant (1/10)).pair a
  exact (constant (-1/10)).pair b

def align (p a b : P2) (r : ℚ) (x : P2) := p-r • b + blend a b x

theorem align_eq (p a b : P2) (r : ℚ) (x : P2) :
    real2 (align p a b r x) = Ten.Contact.centered (real2 p) (real2 a) (real2 b) r (real2 x) := by
  simp only [align,realAdd,realSub,realScale,blend_eq,Ten.Contact.centered,Lock.Plate.world]

theorem alignT {a b : A → P2} (h : ReadPoint w p) (f : ReadPoint w a) (g : ReadPoint w b)
    (t : Qval w d) (k : ReadPoint w q) :
    ReadPoint w fun i => align (p i) (a i) (b i) (d i) (q i) :=
  pointAdd (pointSub h (scaleT t g)) (blendT f g k)

end VertexDecision.Universal.StationTime
