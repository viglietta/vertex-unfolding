import VertexDecision.UniversalStationTimeJaw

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


def armU (up : Bool) : P2 := if up then (1,0) else (-1,0)
def armV (up : Bool) : P2 := if up then (0,-1) else (0,1)

theorem armU_eq (up : Bool) : real2 (armU up) = (Fabric.Tines.rack up true).u := by
  cases up <;> norm_num [armU,real2,Fabric.Tines.rack,Fabric.view,Fabric.hand,
    Fabric.across,Fabric.Tines.inlet,realPt,Trunk.transverse]

theorem armV_eq (up : Bool) : real2 (armV up) = (Fabric.Tines.rack up true).v := by
  cases up <;> norm_num [armV,real2,Fabric.Tines.rack,Fabric.view,Fabric.hand,
    Fabric.shaft,Fabric.Tines.inlet,realPt]

theorem backwards (up : Bool) :
    ¬ 0 < Lock.det (Fabric.Tines.rack up true).u (Fabric.Tines.rack up true).v := by
  rw [← armU_eq,← armV_eq]
  cases up <;> norm_num [Lock.det,real2,armU,armV]

def prong (L : ℚ) (up : Bool) (i : Fin 10) :=
  (1/10:ℚ) • blend (armU up) (armV up) (TileTime.vertex (1/L) i)

theorem prong_eq (L : ℚ) (up : Bool) (i : Fin 10) :
    real2 (prong L up i) = Fabric.Tines.point (Fabric.Tines.rack up true) L i := by
  rw [prong,realScale,blend_eq,armU_eq,armV_eq,TileTime.vertex_eq]
  simp [Fabric.Tines.point,embed]

theorem prongT (l : Qval w L) (up : Bool) (i : Fin 10) :
    ReadPoint w fun x => prong (L x) up i :=
  scaleT (constant (1/10)) (blendT (point (armU up)) (point (armV up))
    (TileTime.vertexT (divQ (constant 1) l) i))

def tines (L : ℚ) (up : Bool) := (List.finRange 10).reverse.map (prong L up)

theorem tines_eq (L : ℚ) (up : Bool) :
    (tines L up).map real2 = Fabric.Tines.outline (Fabric.Tines.rack up true) L := by
  simp only [tines,List.map_map,Function.comp_def,prong_eq,Fabric.Tines.outline,
    ite_eq_right (backwards up),List.map_reverse]

theorem tinesT (l : Qval w L) (up : Bool) :
    Fast w fun x => UniversalRun.outline (tines (L x) up) :=
  fixedT (List.finRange 10).reverse (fun i => prong (L i) up) (prongT l up)

end VertexDecision.Universal.StationTime
