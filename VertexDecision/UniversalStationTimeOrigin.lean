import VertexDecision.UniversalStationTimeTines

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


def rackOrigin (u : ℤ) (z : Slot) (k : Fin 8) (up : Bool) :=
  let p := Lattice.focus u z k - Lattice.grid u (0,50)
  rational u (SocketBlock.center (Bar.scale (u^4)) p up)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)}

theorem rackOrigin_eq (u : ℤ) (a : Brace.Job Q) (up : Bool) :
    real2 (rackOrigin u a.slot a.num up) = Lattice.read u (a.hub u up) :=
  rational_eq _ _

open VertexDecision.Universal.Lattice.Time in
theorem rackOriginT (a : Zval w u) (r : BNat w i) (s : BNat w j) (f : Fin 6) (k : Fin 8)
    (up : Bool) : ReadPoint w fun x => rackOrigin (u x) (slotAt f (i x) (j x)) k up := by
  have p := (focusT a (Small.const f) r s (Small.const k)).sub
    ((Point.const (0,50)).scale (factorT a))
  have d := times (Lattice.Time.fixed 2000000000000) (power a 4)
  exact rationalT a (Lattice.Time.centerT d p up)

def shift (o : P2) (up : Bool) (j : Bar.Node) :=
  -((0,-7/8) : P2) - o - (1/10000000:ℚ) • pair (Brace.loc up j)

theorem shift_eq (u : ℤ) (a : Brace.Job Q) (up : Bool) (j : Bar.Node) :
    real2 (shift (rackOrigin u a.slot a.num up) up j) = Brace.shift u (a.hub u up) up j := by
  rw [shift,realSub,realSub,realNeg,rackOrigin_eq,realScale,pair_eq]
  simp [Brace.shift,Regular.pin,real2]

theorem shiftT (g : ReadPoint w p) (up : Bool) (j : Bar.Node) :
    ReadPoint w fun i => shift (p i) up j :=
  pointSub (pointSub (point (-((0,-7/8):P2))) g)
    (point ((1/10000000:ℚ) • pair (Brace.loc up j)))

def forkShift (o : P2) (up : Bool) := (71/8:ℚ) • armV up - o

theorem forkShift_eq (u : ℤ) (a : Brace.Job Q) (up : Bool) :
    real2 (forkShift (rackOrigin u a.slot a.num up) up) =
      Fabric.Tines.rackShift up true u (a.hub u up) := by
  rw [forkShift,realSub,realScale,armV_eq,rackOrigin_eq]
  simp [Fabric.Tines.rackShift]

theorem forkShiftT (g : ReadPoint w p) (up : Bool) :
    ReadPoint w fun i => forkShift (p i) up :=
  pointSub (point ((71/8:ℚ) • armV up)) g

theorem jawShift_eq (u : ℤ) (a : Brace.Job Q) (up : Bool) :
    real2 (-rackOrigin u a.slot a.num up) = Jaw.offset (Bar.scale (u^4)) (a.pos u) up := by
  rw [realNeg,rackOrigin_eq]
  rfl

end VertexDecision.Universal.StationTime
