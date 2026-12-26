import VertexDecision.UniversalStationTimeMember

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


def hinge : Hinge := fun u L z m =>
  TileTime.centered (-rational u (Device.root u z m))
    (member (1/L) (rate u) (rational u (Lattice.firstTip u z)) m)

theorem hinge_ok : HingeFit hinge := by
  intro u L h large big z m
  dsimp only [hinge]
  apply centered_eq
  · rw [realNeg,rational_eq]
    rfl
  rw [member_eq,rate_eq,rational_eq,(Lattice.firstTip_ok h z).read_eq h]
  simp only [Rat.cast_div,Rat.cast_one]
  rfl

open VertexDecision.Universal.Lattice.Time in
theorem rootT (a : Zval w u) (r : BNat w i) (s : BNat w j) (f : Fin 6) (m : Lattice.Member) :
    Point w fun x => Device.root (u x) (slotAt f (i x) (j x)) m := by
    have b := Lattice.Time.tipT a (Small.const f) r s
    have c := focusT a (Small.const f) r s (Small.const 3)
    have d := xyT (times (factorT a) (Lattice.Time.fixed 8)) (fortiethsT a 35)
    have v := xyT (Lattice.Time.fixed 0) (minus (fortiethsT a 115) (squareT a))
    cases m
    · exact b.add v
    · exact (secondT a b).sub v
    · exact Point.const 0
    · exact Point.const 0
    · exact c.add d
    exact c.sub d

theorem hinge_time : HingeTime hinge := by
  intro m A w u L i j a b r s f
  dsimp only [hinge]
  apply centeredT
  · exact pointNeg (rationalT a (rootT a r s f m))
  exact memberT (divQ (constant 1) b) (rateT a)
    (rationalT a (Lattice.Time.tipT a (Small.const f) r s)) m

end VertexDecision.Universal.StationTime
