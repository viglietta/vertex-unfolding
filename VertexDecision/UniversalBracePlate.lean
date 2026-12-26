import VertexDecision.UniversalBraceSites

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

def mode (up : Bool) (i : Bar.Node) (a b : Bool) : Regular.Mask := fun t =>
  if t = axis (head up i) then some (!a)
  else if t = axis (foot up i) then some b else none

theorem small (up : Bool) (i : Bar.Node) (a b : Bool) : Regular.Few (mode up i a b) := by
  unfold mode
  generalize axis (head up i) = s
  generalize axis (foot up i) = t
  fin_cases s <;> fin_cases t <;> simp [Regular.Few]

def shift (u : ℤ) (c : XY) (up : Bool) (i : Bar.Node) :=
  -Regular.pin - Lattice.read u c - (1/10000000:ℝ) • realPt (loc up i)

def atPin (u : ℤ) (c : XY) (up : Bool) (i : Bar.Node) := rackPoint u c (SocketBlock.post up i)

theorem position (h : 0 < u) (c : XY) (d : XY) (up : Bool) (i : Bar.Node) :
    atCorner (shift u c up i) (unit u)⁻¹ (rackPoint u c d) =
      Regular.move ((1/10000000:ℝ) • realPt (d - loc up i)) := by
  have p : (0:ℝ) < u := by exact_mod_cast h
  ext <;> simp [atCorner,shift,rackPoint,Lattice.read,Bar.point,Bar.scale,
    Lattice.unit_eq,realPt,Regular.move] <;> field_simp <;> ring

theorem marked {p : Pt} (a : step 0 p) :
    Regular.move ((1/10000000:ℝ) • realPt (Lattice.along 8750000 p)) =
      Regular.contact (axis p) := by
  have b := Trunk.near_iff.mpr a
  simp only [Trunk.neighbors,List.mem_cons,List.not_mem_nil,or_false] at b
  rcases b with rfl|rfl|rfl|rfl <;> ext <;>
    norm_num [Regular.contact,Regular.move,Regular.pin,axis,Regular.spin,Regular.turn,realPt,Lattice.along]

theorem front (h : 0 < u) (c : XY) (up : Bool) (i : Bar.Node) :
    atCorner (shift u c up i) (unit u)⁻¹ (atPin u c up i) = Regular.contact (axis (head up i)) := by
  rw [atPin,position h,loc,sub_sub_cancel]
  exact marked (head_step up i)

theorem back (h : 0 < u) (c : XY) (up : Bool) (a : Plain i) :
    atCorner (shift u c up i) (unit u)⁻¹ (atPin u c up (after i)) =
      Regular.contact (axis (foot up i)) := by
  rw [atPin,position h,← outer,(verified up a).2.1,add_sub_cancel_left]
  exact marked (course_step _ _)

theorem corner (h : 0 < u) (c : XY) (up : Bool) (a : Plain i)
    {δ : ℝ} {b : Regular.Mask} (z : x = atPin u c up i ∨ x = atPin u c up (after i)) :
    atCorner (shift u c up i) (unit u)⁻¹ x ∈ Regular.outline δ b := by
  rcases z with rfl|rfl
  · rw [front h]; exact Regular.move_point (Regular.point _ _ _)
  rw [back h c up a]
  exact Regular.move_point (Regular.point _ _ _)

theorem core (h : 0 < u) (c : XY) (up : Bool) (a : Plain i)
    {δ : ℝ} {b : Regular.Mask} (z : x ∈ SocketBlock.corners up i) :
    atCorner (shift u c up i) (unit u)⁻¹ (rackPoint u c x) ∈
      convexHull ℝ (Regular.outline δ b) := by
  rcases (verified up a).2.2 _ z with rfl|rfl|v
  · exact subset_convexHull ℝ _ (corner h _ up a (.inl rfl))
  · exact subset_convexHull ℝ _ (corner h _ up a (.inr rfl))
  rw [position h]
  apply Regular.move_core
  apply Regular.diamond
  · have q : |(x.1:ℝ)-(loc up i).1| ≤ 2000000 := by exact_mod_cast v.1
    simp only [realPt,smul_eq_mul,Prod.fst_sub,Int.cast_sub,abs_mul]
    norm_num; linarith
  have q : |(x.2:ℝ)-(loc up i).2| ≤ 2000000 := by exact_mod_cast v.2
  simp only [realPt,smul_eq_mul,Prod.snd_sub,Int.cast_sub,abs_mul]
  norm_num; linarith

end VertexDecision.Universal.Brace

