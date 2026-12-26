import VertexDecision.UniversalStationTimeFlags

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


def rackAt (u : ℤ) (L : ℚ) (l up : Bool) (o : P2) (i : Bar.Node) : Diagram :=
  if i = .arm false 17 then ⟨jaw (1/L) (delta u) up false,-o⟩
  else if i = .arm true 17 then ⟨jaw (1/L) (delta u) up true,-o⟩
  else if i = .fork then ⟨tines L up,forkShift o up⟩
  else ⟨TileTime.regular L (mask l up i),shift o up i⟩

def rack : Rack
  | u,_,_,_,l,.stick => ⟨stick u l,0⟩
  | u,L,_,_,_,.cap => ⟨cap (1/L) (delta u),0⟩
  | u,L,z,k,l,.rack up i => rackAt u L l up (rackOrigin u z k up) i

theorem rackAtT (t : Zval w u) (r : Qval w L) (l up : Bool) (x : ReadPoint w p)
    (k : Bar.Node) : Fast w fun i => ink (rackAt (u i) (L i) l up (p i) k) := by
  have d := divQ (constant 1) r
  have c := deltaT t
  unfold rackAt
  by_cases a : k = .arm false 17
  · simp only [ite_eq_left a]
    exact (jawT d c up false).pair (pointNeg x)
  by_cases b : k = .arm true 17
  · simp only [ite_eq_right a,ite_eq_left b]
    exact (jawT d c up true).pair (pointNeg x)
  by_cases g : k = .fork
  · simp only [ite_eq_right a,ite_eq_right b,ite_eq_left g]
    exact (tinesT r up).pair (forkShiftT x up)
  simp only [ite_eq_right a,ite_eq_right b,ite_eq_right g]
  exact (TileTime.regularT r (mask l up k)).pair (shiftT x up k)

theorem rack_time : RackTime rack := by
  intro k l b A w u L i j a h r s f
  cases b with
  | stick => exact (stickT a l).pair (point 0)
  | cap => exact (capT (divQ (constant 1) h) (deltaT a)).pair (point 0)
  | rack up v => exact rackAtT a h l up (rackOriginT a r s f k up) v

end VertexDecision.Universal.StationTime
