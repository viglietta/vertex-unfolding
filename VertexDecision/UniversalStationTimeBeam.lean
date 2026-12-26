import VertexDecision.UniversalStationTimeCheck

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


def rod (u : ℤ) (long : Bool) : P2 := (if long then (delta u)^2 else 0,100)

theorem rod_eq (u : ℤ) (long : Bool) : real2 (rod u long) = Supply.Bank.input u long := by
  cases long <;> simp [Supply.Bank.input,rod,real2,delta_eq,← pow_mul]

theorem rodT (a : Zval w u) (long : Bool) : ReadPoint w fun i => rod (u i) long := by
  cases long
  · exact point (0,100)
  exact (sqT (deltaT a)).pair (constant 100)

def pattern : Fin 6 → P2
  | 0 => (0,0)
  | 1 => (1,-50001)
  | 2 => (2,-100000)
  | 3 => (4,0)
  | 4 => (3,50001)
  | 5 => (2,100000)

theorem pattern_eq (i : Fin 6) : real2 (pattern i) = Beam.pattern i := by
  fin_cases i <;> simp [real2,pattern,Beam.pattern]

def shapeAt (v x : P2) : P2 :=
  (x.1/4*v.1-x.2/10^17*v.2,x.1/4*v.2+x.2/10^17*v.1)

theorem shapeAt_eq (v x : P2) :
    real2 (shapeAt v x) = Beam.shapeAt (real2 v) (real2 x) := by
  simp [real2,shapeAt,Beam.shapeAt]

theorem shapeAtT (t : ReadPoint w p) (x : P2) : ReadPoint w fun i => shapeAt (p i) x := by
  have a := constant (w:=w) (x.1/4)
  have b := constant (w:=w) (x.2/10^17)
  exact (subQ (mulQ a (left t)) (mulQ b (right t))).pair
    (addQ (mulQ a (right t)) (mulQ b (left t)))

def stick (u : ℤ) (long : Bool) :=
  ringAt fun i => shapeAt (rod u long) (pattern i)

theorem stick_eq (u : ℤ) (long : Bool) :
    (stick u long).map real2 = Beam.body (Supply.Bank.input u long) := by
  simp only [stick,ringAt,List.map_map,Function.comp_def,shapeAt_eq,rod_eq,pattern_eq,
    Beam.body,PhysicalHinge.cycle]

theorem stickT (a : Zval w u) (long : Bool) :
    Fast w fun i => UniversalRun.outline (stick (u i) long) := by
  unfold stick
  apply ringAtT
  exact fun k => shapeAtT (rodT a long) (pattern k)

def triangle : Fin 3 → P2
  | 0 => (0,0)
  | 1 => (4/25,3/25)
  | 2 => (-3/25,4/25)

theorem triangle_eq (i : Fin 3) : real2 (triangle i) = Ten.End.triangle i := by
  fin_cases i <;> simp [real2,triangle,Ten.End.triangle]

def reset (x : P2) : P2 := ((4*x.1+3*x.2)/5,(4*x.2-3*x.1)/5)

theorem reset_eq (x : P2) : real2 (reset x) = Beam.reset (real2 x) := by
  simp [real2,reset,Beam.reset]

theorem resetT (r : ReadPoint w p) : ReadPoint w fun i => reset (p i) :=
  (divQ (addQ (mulQ (constant 4) (left r)) (mulQ (constant 3) (right r))) (constant 5)).pair
    (divQ (subQ (mulQ (constant 4) (right r)) (mulQ (constant 3) (left r))) (constant 5))

def cap (d δ : ℚ) := ringAt fun i => reset (shape d δ triangle Ten.End.pendant i)

theorem cap_eq (d δ : ℚ) : (cap d δ).map real2 = Beam.hat d δ := by
  simp only [cap,ringAt,List.map_map,Function.comp_def,reset_eq,shape_eq d δ triangle_eq,
    Beam.hat,PhysicalHinge.cycle]

theorem capT (a : Qval w d) (b : Qval w e) :
    Fast w fun i => UniversalRun.outline (cap (d i) (e i)) := by
  unfold cap
  apply ringAtT
  exact fun k => resetT (shapeT a b (f:=fun _ => triangle) (fun j => point (triangle j))
    Ten.End.pendant k)

end VertexDecision.Universal.StationTime
