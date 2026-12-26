import VertexDecision.UniversalBraceArrange
import VertexDecision.UniversalJawFit
import VertexDecision.UniversalDeviceProfile

noncomputable section
namespace VertexDecision.Universal.Brace
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Bar.Node
open VertexDecision.Universal.Wire (Sheet route)
open VertexDecision.Universal.Lattice (unit)
open Fabric (view course course_step)
open Fabric.Tines (rack rackPoint)
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {up : Bool} {i j : Bar.Node} {x c : XY} {L : ℚ}

open PhysicalHinge (cycle occurs nine ten take_map corners_map)
open Ten.End
open Ten.World
variable {d δ r : ℝ}

def jaw (d δ : ℝ) (up b : Bool) : List V2 :=
  (if up then cycle (Jaw.upper d δ b) else cycle (Jaw.outline d δ b)).map (Jaw.toBoard b)

theorem jaw_corners (d δ : ℝ) (up b : Bool) :
    Lock.Plate.corners (jaw d δ up b) = Jaw.vertices d δ up b := by
  rw [jaw,corners_map]
  cases up <;> simp only [ite_true,Bool.false_eq_true,ite_false,occurs,Jaw.vertices]

theorem cheek (r : Range d δ) (tiny : δ ≤ 1/10000000000) (up b : Bool) :
    Lock.Plate.Perimeter (jaw d δ up b) := by
  apply take_map _ _ (show (0:ℝ) < 1 by norm_num)
  · intro x y z
    rw [one_mul]
    exact Jaw.direct b x y z
  cases up
  · exact ten (Jaw.strict r b)
  exact nine (Jaw.both r tiny b).2.strict

def lip (b : Bool) := view (course_step false (.arm b 16)) true true

theorem board_eq (b : Bool) : Jaw.toBoard b = embed (lip b) (Jaw.rear b) 1 := by
  funext z
  cases b <;> ext <;> norm_num [Jaw.toBoard,Jaw.rear,embed,lip,course,view,Fabric.hand,
    Fabric.shaft,Fabric.across,Trunk.transverse,realPt,Bar.localPoint,Bar.joint,Bar.hand,
    Bar.line,Lock.place] <;> ring

theorem lip_cover (big : 40000 ≤ r) (a : Range (1/r) δ) (tiny : δ ≤ 1/10000000000)
    (up b : Bool) :
    Device.Cover r (lip b) (Jaw.rear b) (Jaw.vertices (1/r) δ up b) := by
  rw [Jaw.vertices,board_eq]
  obtain ⟨k,l⟩ := Jaw.both a tiny b
  cases up
  · have f := Device.wide (d:=1/r) k.strict (by decide) (by decide) (by
      cases b <;> norm_num [Jaw.outline,Jaw.lower,shape,Ten.End.expand,jawR,jawL,
        Ten.End.front,lowerR,lowerL,Ten.End.frac,at_zero])
    apply f.1.covers big f.2.1 f.2.2 (b:=23/8) (by norm_num)
    apply subset_convexHull ℝ _
    refine ⟨Jaw.tip b,?_⟩
    cases b <;> norm_num [Jaw.outline,Jaw.lower,Jaw.tip,shape,Ten.End.expand,jawR,
      jawL,Ten.End.front,lowerR,lowerL,Ten.End.frac,at_zero]
  have f := Device.wide (d:=1/r) l.strict (by decide) (by decide) (by
    cases b <;> norm_num [Jaw.upper,upperR,upperL,shape,Ten.End.expand,jawR,jawL,
      Ten.End.front,pointed,Ten.End.frac,at_zero])
  apply f.1.covers big f.2.1 f.2.2 (b:=23/8) (by norm_num)
  apply subset_convexHull ℝ _
  refine ⟨6,?_⟩
  cases b <;> norm_num [Jaw.upper,upperR,upperL,shape,Ten.End.expand,jawR,jawL,
    Ten.End.front,pointed,Ten.End.frac,at_zero]

end VertexDecision.Universal.Brace

