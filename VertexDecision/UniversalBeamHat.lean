import VertexDecision.UniversalBeam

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

def reset (x : V2) : V2 := ((4*x.1+3*x.2)/5,(4*x.2-3*x.1)/5)
def hat (d δ : ℝ) := (cycle (shape d δ triangle pendant)).map reset

theorem reset_area (x y z : V2) :
    Lock.det (reset y-reset x) (reset z-reset x) = Lock.det (y-x) (z-x) := by
  simp [reset,Lock.det]; ring

theorem top (a : Range d δ) : Perimeter (hat d δ) := by
  apply take_map (nine (pendant_certified a).strict) _ (show (0:ℝ) < 1 by norm_num)
  simp only [one_mul]
  exact reset_area

theorem hat_size (d δ : ℝ) : (hat d δ).length = 9 := by simp [hat,cycle]

theorem hat_pins (d δ : ℝ) :
    (0:V2) ∈ Lock.Plate.corners (hat d δ) ∧
    ((1/5,0):V2) ∈ Lock.Plate.corners (hat d δ) ∧
    ((0,1/5):V2) ∈ Lock.Plate.corners (hat d δ) := by
  have x (i : Fin 9) : reset (shape d δ triangle pendant i) ∈ Lock.Plate.corners (hat d δ) :=
    List.mem_map.mpr ⟨_,show _ ∈ Lock.Plate.corners (cycle (shape d δ triangle pendant)) by
      rw [occurs]; exact Set.mem_range_self i,rfl⟩
  refine ⟨?_,?_,?_⟩
  · convert x 0 using 1
    ext <;> norm_num [reset,shape,Ten.End.expand,pendant,triangle,frac,at_zero]
  · convert x 3 using 1
    ext <;> norm_num [reset,shape,Ten.End.expand,pendant,triangle,frac,at_zero]
  · convert x 6 using 1
    ext <;> norm_num [reset,shape,Ten.End.expand,pendant,triangle,frac,at_zero]

theorem read_zero (u : ℤ) : read u 0 = 0 := by simp [Lattice.read,realPt]
theorem hat_keep (h : 0 < u) (d δ : ℝ)
    {x : XY} (e : x ∈ [0,Bar.firstLeg (Bar.scale (u^4)),Bar.lastLeg (Bar.scale (u^4))]) :
    read u x ∈ Lock.Plate.corners (hat d δ) := by
  obtain ⟨a,b,c⟩ := hat_pins d δ
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl
  · rwa [read_zero]
  · convert b using 1
    apply At.read_eq _ h
    ext <;> simp [realPt,Bar.firstLeg,Bar.scale,Lattice.unit_eq]; ring
  convert c using 1
  apply At.read_eq _ h
  ext <;> simp [realPt,Bar.lastLeg,Bar.scale,Lattice.unit_eq]; ring

open Distance (barMark)
theorem keep (h : 0 < u) (long : Bool) {x : XY} (e : x ∈ [(barMark h long).origin,
    (barMark h long).left,(barMark h long).tip,(barMark h long).right]) :
    read u x ∈ Lock.Plate.corners (body (input u long)) := by
  obtain ⟨a,b,c,d⟩ := point (input u long)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl
  · change read u 0 ∈ _
    rwa [read_zero]
  · rwa [(Supply.Bank.one h long).read_eq h]
  · rwa [(Supply.Bank.goal h long).read_eq h]
  rwa [(Supply.Bank.two h long).read_eq h]

end VertexDecision.Universal.Beam
