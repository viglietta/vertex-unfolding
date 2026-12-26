import VertexDecision.UniversalStationTimeLink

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


def member (d s : ℚ) (o : P2) : Lattice.Member → List P2
  | .top => ringAt (fun i => align o (-1,0) (0,-1) (23/8-s^2) (tip d (s^2) i))
  | .low => ringAt (fun i => align (o+(0,-2*s^2)) (1,0) (0,1) (23/8-s^2) (tip d (s^2) i))
  | .upperKey => ringAt (fun i => o+(8,-s^2)-leaf d i)
  | .lowerKey => ringAt (fun i => o+(0,-2*s^2)-(8,-s^2)+leaf d i)
  | .first | .last => links (s^2)

theorem member_eq (d s : ℚ) (o : P2) (m : Lattice.Member) :
    (member d s o m).map real2 = PhysicalHinge.rim d s (real2 o) m := by
  cases m
  · simp only [member,PhysicalHinge.rim,PhysicalHinge.cycle,ringAt,List.map_map,
      Function.comp_def,align_eq,tip_eq]
    simp [real2,Lock.E,Lock.N]
  · simp only [member,PhysicalHinge.rim,PhysicalHinge.cycle,ringAt,List.map_map,
      Function.comp_def,align_eq,tip_eq,realAdd]
    simp [real2,Lock.E,Lock.N,Universal.second]
  · exact links_eq s
  · exact links_eq s
  · simp only [member,PhysicalHinge.rim,PhysicalHinge.cycle,ringAt,List.map_map,
      Function.comp_def,realAdd,realSub,leaf_eq]
    simp [real2,Universal.hub]
  simp only [member,PhysicalHinge.rim,PhysicalHinge.cycle,ringAt,List.map_map,
    Function.comp_def,realAdd,realSub,leaf_eq]
  simp [real2,Universal.second,Universal.hub]

theorem memberT (a : Qval w d) (b : Qval w s) (o : ReadPoint w p) (m : Lattice.Member) :
    Fast w fun i => UniversalRun.outline (member (d i) (s i) (p i) m) := by
  have t := sqT b
  have k := subQ (constant (23/8)) t
  have e : ReadPoint w fun i => (0,-2*s i^2) := (constant 0).pair (mulQ (constant (-2)) t)
  have f : ReadPoint w fun i => (8,-s i^2) := (constant 8).pair (negQ t)
  cases m <;> simp only [member]
  · apply ringAtT
    intro j
    exact alignT o (point (-1,0)) (point (0,-1)) k (tipT a t j)
  · apply ringAtT
    intro j
    exact alignT (pointAdd o e) (point (1,0)) (point (0,1)) k (tipT a t j)
  · exact linksT t
  · exact linksT t
  · apply ringAtT
    intro j
    exact pointSub (pointAdd o f) (leafT a j)
  apply ringAtT
  intro j
  exact pointAdd (pointSub (pointAdd o e) f) (leafT a j)

end VertexDecision.Universal.StationTime
