import VertexDecision.UniversalBeamReady
import VertexDecision.UniversalJawClear
import VertexDecision.UniversalSupplyBar

noncomputable section
namespace VertexDecision.Universal.Measure
open Flare Ten.End UniversalWrite
open Lock.Plate (hand)
open PhysicalHinge (Direct turn turn_view turn_direct shift shift_view shift_direct)
open Ten.World (Pose)
open Branches (Turn)
open Supply.Bank (input)
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option Elab.async false

variable {d δ t : ℝ} {u : ℤ} {x y o v w : V2} {up b : Bool}

structure Span (v : V2) : Prop where
  tiny : |v.1| ≤ 1/10^10
  lo : 99 ≤ v.2
  hi : v.2 ≤ 101

def stick (v : V2) := Lock.Plate.corners (Beam.body v)
def pendantAt (d δ : ℝ) := Set.range (shape d δ triangle pendant)

theorem beam (g : Span v) (p : x ∈ stick v) :
    |x.1| ≤ (1/40000000000)*x.2 ∧
    |x.1-v.1| ≤ (1/40000000000)*(v.2-x.2) := by
  rw [stick,Beam.body,PhysicalHinge.corners_map,PhysicalHinge.occurs] at p
  obtain ⟨_,⟨i,rfl⟩,rfl⟩ := p
  obtain ⟨l,r⟩ := abs_le.mp g.tiny
  fin_cases i <;> norm_num [Beam.shapeAt,Beam.pattern,Fin.reduceFinMk,abs_le] <;>
    repeat' first | apply And.intro | linarith only [l,r,g.lo,g.hi]

theorem beam_hull (g : Span v) (p : x ∈ convexHull ℝ (stick v)) :
    |x.1| ≤ (1/40000000000)*x.2 ∧
    |x.1-v.1| ≤ (1/40000000000)*(v.2-x.2) := by
  constructor
  · simpa using hull_cone (p:=0) (k:=1/40000000000) (fun y a => by simpa using (beam g a).1) p
  have a := hull_cone (p:=v) (k:=-(1/40000000000)) (fun y a => by linarith only [(beam g a).2]) p
  linarith only [a]

theorem pendant_zero (d δ : ℝ) : 0 ∈ pendantAt d δ :=
  ⟨0, by ext <;> norm_num [shape,Ten.End.expand,pendant,triangle,frac,at_zero]⟩

theorem pendant_edge (a : Range d δ) (p : x ∈ pendantAt d δ) :
    |x.1| ≤ 3/2*x.2 ∧ x.2 ≤ 1/5 := by
  obtain ⟨i,rfl⟩ := p
  have u : 0 < 1-τ δ := by linarith only [a.tiny]
  have e := mul_pos (mul_pos a.bend_pos a.positive) u
  have l := mul_le_mul_of_nonneg_right a.bend_hi a.positive.le
  have k := mul_le_of_le_one_right (mul_pos a.bend_pos a.positive).le
    (show 1-τ δ ≤ 1 by linarith only [a.positive])
  fin_cases i <;>
    norm_num [shape,Ten.End.expand,pendant,triangle,frac,bend,Fin.reduceFinMk,abs_le] <;>
    repeat' first | apply And.intro | linarith only [a.bend_hi,a.bend_pos,a.positive,a.tiny,e,l,k]

theorem pendant_hull (a : Range d δ) (p : x ∈ convexHull ℝ (pendantAt d δ)) :
    |x.1| ≤ 3/2*x.2 ∧ x.2 ≤ 1/5 := by
  refine ⟨?_,hull_heights (fun y e => (pendant_edge a e).2) p⟩
  simpa using hull_cone (p:=0) (k:=3/2) (fun y e => by simpa using (pendant_edge a e).1) p

end VertexDecision.Universal.Measure
