import VertexDecision.UniversalPhysicalHingeRings
import VertexDecision.UniversalSupplyBarAct

noncomputable section
namespace VertexDecision.Universal.Beam
open Flare Ten.End
open PhysicalHinge (cycle occurs take_map nine ten)
open Lock.Plate (Perimeter)
open Supply.Bank (edge input)
open VertexDecision.Universal.Lattice (At read unit rate)
set_option maxHeartbeats 550000
set_option maxRecDepth 4096
set_option Elab.async false
variable {d δ : ℝ} {u : ℤ} {h : 0 < u}

def pattern : Fin 6 → V2
  | 0 => (0,0)
  | 1 => (1,-50001)
  | 2 => (2,-100000)
  | 3 => (4,0)
  | 4 => (3,50001)
  | 5 => (2,100000)

theorem strict : Strict pattern := by
  have z : CCW pattern := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [pattern,Plane.det,Fin.reduceFinMk,Fin.reduceAdd]
  refine ⟨z,?_,by decide⟩
  rw [Set.ncard_range_of_injective (z.distinct (by decide))]
  simp

theorem rim : Perimeter (cycle pattern) :=
  ⟨PhysicalHinge.triple strict 2 (by decide) (by decide),pattern 0,rfl,
    PhysicalHinge.adjacent strict 0,PhysicalHinge.adjacent strict 1,PhysicalHinge.adjacent strict 2,
    PhysicalHinge.adjacent strict 3,PhysicalHinge.adjacent strict 4,PhysicalHinge.adjacent strict 5,trivial⟩

def shapeAt (v x : V2) : V2 :=
  (x.1/4*v.1-x.2/10^17*v.2,x.1/4*v.2+x.2/10^17*v.1)

def body (v : V2) := (cycle pattern).map (shapeAt v)

theorem bounds (v : V2) : (body v).length = 6 := by simp [body,cycle]

theorem boundary (v : V2) (p : 0 < v.2) : Perimeter (body v) := by
  apply take_map rim _ (show 0 < (v.1^2+v.2^2)/(4*10^17) by positivity)
  intro x y z
  simp [shapeAt,Lock.det]
  ring

theorem along (v : V2) (i : Fin 6) :
    shapeAt v (pattern i) ∈ Lock.Plate.corners (body v) :=
  List.mem_map.mpr ⟨_,show pattern i ∈ Lock.Plate.corners (cycle pattern) by
    rw [occurs]; exact Set.mem_range_self _,rfl⟩

theorem point (v : V2) :
    (0:V2) ∈ Lock.Plate.corners (body v) ∧ v ∈ Lock.Plate.corners (body v) ∧
    edge v (1/10^12) ∈ Lock.Plate.corners (body v) ∧
    edge v (-1/10^12) ∈ Lock.Plate.corners (body v) := by
  refine ⟨?_,?_,?_,?_⟩
  · convert along v 0 using 1
    ext <;> norm_num [shapeAt,pattern]
  · convert along v 3 using 1
    ext <;> norm_num [shapeAt,pattern]
  · convert along v 5 using 1
    ext <;> norm_num [shapeAt,pattern,edge] <;> ring
  · convert along v 2 using 1
    ext <;> norm_num [shapeAt,pattern,edge] <;> ring

end VertexDecision.Universal.Beam
