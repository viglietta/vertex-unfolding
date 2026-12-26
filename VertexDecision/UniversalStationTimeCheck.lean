import VertexDecision.UniversalStationTimeFace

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


def checkRim (u : ℤ) (L : ℚ) (z : Slot) (k : Fin 8) (t : Build.Test) (b : Bool) :=
  let p := rational u (Lattice.focus u z k)
  let h := testRise (delta u) t
  let v := across z k
  let w := alongSide z k
  if b then face (1/L) (delta u) (slope k t) h (p-h • w) (-v) (-w)
  else face (1/L) (delta u) (slope k t) 0 p v w

theorem checkRim_eq {u : ℤ} (h : 0 < u) (L : ℚ) (z : Slot) (k : Fin 8)
    (t : Build.Test) (b : Bool) :
    (checkRim u L z k t b).map real2 = PhysicalCheck.plate (1/L) u z k t b := by
  cases b <;> simp [checkRim,PhysicalCheck.plate,face_eq,realNeg,realSub,realScale,
    rational_eq,(Lattice.focus_ok u z k).read_eq h,across_eq,along_eq,slope_eq,rise_eq,delta_eq]

theorem checkRimT (a : Zval w u) (l : Qval w L) (r : BNat w i) (s : BNat w j)
    (f : Fin 6) (k : Fin 8) (t : Build.Test) (b : Bool) :
    Fast w fun x => UniversalRun.outline (checkRim (u x) (L x) (slotAt f (i x) (j x)) k t b) := by
  have p := rationalT a (Lattice.Time.focusT a (Small.const f) r s (Small.const k))
  have h := riseT (deltaT a) t
  have d := divQ (constant 1) l
  let v := across (slotAt f 0 0) k
  let g := alongSide (slotAt f 0 0) k
  cases b
  · apply (faceT d (deltaT a) (slope k t) (constant 0) p v g).change
    intro x
    simp only [checkRim,Bool.false_eq_true,ite_false,(axes_eq f (i x) (j x) k).1,
      (axes_eq f (i x) (j x) k).2,v,g]
  apply (faceT d (deltaT a) (slope k t) h (pointSub p (scaleT h (point g))) (-v) (-g)).change
  intro x
  simp only [checkRim,ite_true,(axes_eq f (i x) (j x) k).1,(axes_eq f (i x) (j x) k).2,v,g]

def check : Check := fun u L z k t b =>
  TileTime.centered (-rational u (Wire.seat u z k (.check t) (!b) false)) (checkRim u L z k t b)

theorem check_ok : CheckFit check := by
  intro u L h large big z k t b
  dsimp only [check]
  apply centered_eq
  · rw [realNeg,rational_eq]
    rfl
  exact checkRim_eq h L z k t b

theorem seatT (a : Zval w u) (r : BNat w i) (s : BNat w j) (f : Fin 6) (k : Fin 8)
    (t : Build.Test) (b : Bool) :
    Point w fun x => Wire.seat (u x) (slotAt f (i x) (j x)) k (.check t) (!b) false := by
  have v := Lattice.Time.focusT a (Small.const f) r s (Small.const k)
  have w := (Lattice.Time.sideT (w:=w) (Small.const f) (Small.const k) i j).scale
    (Lattice.Time.fortiethsT a 115)
  cases b
  · exact v.sub w
  exact v.add w

theorem check_time : CheckTime check := by
  intro k t b A w u L i j a l r s f
  dsimp only [check]
  apply centeredT
  · exact pointNeg (rationalT a (seatT a r s f k t b))
  exact checkRimT a l r s f k t b

end VertexDecision.Universal.StationTime
