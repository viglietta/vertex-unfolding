import VertexDecision.UniversalStationTimeRack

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


variable {n m : ℕ} {Q : Fin m → Equation (Fin n)}

theorem jaw_fit (u : ℤ) (L : ℚ) (a : Brace.Job Q) (up b : Bool) :
    TileTime.Fits ⟨jaw (1/L) (delta u) up b,-rackOrigin u a.slot a.num up⟩
      (Brace.jaw (1/L) (Lattice.rate u^2) up b) (Jaw.offset (Bar.scale (u^4)) (a.pos u) up) := by
  refine ⟨?_,jawShift_eq u a up⟩
  simp only [jaw_eq,delta_eq,Rat.cast_div,Rat.cast_one]

theorem ordinary_fit {u : ℤ} (h : 0 < u) (L : ℚ) (a : Brace.Job Q) (up : Bool) (i : Bar.Node) :
    TileTime.Fits ⟨TileTime.regular L (mask a.long up i),shift (rackOrigin u a.slot a.num up) up i⟩
      (Regular.rim (1/(10*L)) (a.mask (Beam.finalSense (h:=h)) up i))
      (Brace.shift u (a.hub u up) up i) := by
  rw [mask_eq]
  exact ⟨TileTime.regular_eq L _,shift_eq u a up i⟩

theorem rack_ok : RackFit rack := by
  intro n m Q u L h large big a p e
  cases p with
  | stick =>
    exact ⟨stick_eq u a.long,by change real2 0 = (0:V2); simp [real2]⟩
  | cap =>
    change TileTime.Fits ⟨cap (1/L) (delta u),0⟩ (Beam.hat (1/L) (Lattice.rate u^2)) 0
    refine ⟨?_,by simp [real2]⟩
    simp only [cap_eq,delta_eq,Rat.cast_div,Rat.cast_one]
  | rack up i =>
    by_cases t : i = .arm false 17
    · subst i
      exact jaw_fit u L a up false
    by_cases r : i = .arm true 17
    · subst i
      exact jaw_fit u L a up true
    by_cases f : i = .fork
    · subst i
      exact ⟨tines_eq L up,forkShift_eq u a up⟩
    simp only [rack,rackAt,ite_eq_right t,ite_eq_right r,ite_eq_right f,Beam.socket,
      dite_eq_right t,dite_eq_right r,dite_eq_right f]
    exact ordinary_fit h L a up i

end VertexDecision.Universal.StationTime
