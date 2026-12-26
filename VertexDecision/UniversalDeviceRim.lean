import VertexDecision.UniversalRegularMounted
import VertexDecision.UniversalPhysicalCheck

noncomputable section
namespace VertexDecision.Universal.Device
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (rate read unit LeadsOf Address Leads Parts Member)
open Wire (Sheet Frame route)
open Ten.World (Pose)
open Lock.Plate (Perimeter)
open scoped Classical
set_option synthInstance.maxSize 16384

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u} {p : Address Q}
    {l : LeadsOf u h Q} {i : Fin 8} {z : Slot} {t : Build.Test} {L : ℚ} {x : XY}

structure Cover (L : ℝ) (T : Pose) (p : V2) (A : Set V2) : Prop where
  slim : Fabric.Slim (embed T p (Fabric.factor L) ⁻¹' convexHull ℝ A) L
  roof : Ten.Opening.Roof L (embed T p (Fabric.factor L) ⁻¹' A)

open Tilt (real2)
open VertexMachine.UniversalRun (receiver)

theorem Cover.contains {T : Pose} {v : V2} {A : Set V2} (a : Cover L T v A) :
    ∀ z ∈ Stock.shown L 0 (.inl true), embed T v (Fabric.factor L) z ∈ convexHull ℝ A := by
  rintro _ ⟨q,hq,rfl⟩
  change q ∈ receiver L at hq
  simp only [receiver,List.mem_cons,List.not_mem_nil,or_false] at hq
  change real2 q ∈ embed T v (Fabric.factor L) ⁻¹' convexHull ℝ A
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · simpa [real2] using a.slim.left
  · simpa [real2] using a.slim.knee
  · simpa [real2,show ((0,0):V2) = 0 from rfl] using a.slim.zero
  · simpa [real2] using a.slim.right
  simpa [real2] using a.slim.high

structure Raw (u : ℤ) where
  rim : List V2
  root : XY
  rich : Perimeter rim
  size : rim.length ≤ 10
  root_pin : read u root ∈ Lock.Plate.corners rim

namespace Raw
variable (r : Raw u)

def origin := -(read u r.root)
def move (x : V2) := r.origin + x
def centered := r.rim.map r.move

theorem circle : Perimeter r.centered :=
  PhysicalHinge.take_map r.rich r.move (show (0:ℝ) < 1 by norm_num)
    (by intro x y z; simp [move])

theorem range : Lock.Plate.corners r.centered = r.move '' Lock.Plate.corners r.rim :=
  PhysicalHinge.corners_map _ _

theorem zero : 0 ∈ Lock.Plate.corners r.centered := by
  rw [r.range]
  exact ⟨_,r.root_pin,neg_add_cancel _⟩

theorem bound : r.centered.length ≤ 10 := by
  rw [centered,List.length_map]
  exact r.size

theorem prior (a : read u x ∈ Lock.Plate.corners r.rim) :
    atCorner r.origin (unit u)⁻¹ x ∈ Lock.Plate.corners r.centered := by
  rw [r.range]
  exact Set.mem_image_of_mem r.move a

theorem inside {v : V2} (a : v ∈ convexHull ℝ (Lock.Plate.corners r.rim)) :
    r.move v ∈ convexHull ℝ (Lock.Plate.corners r.centered) := by
  rw [r.range,StrictTree.move_hull (f:=r.move) (by intro x y; simp [move])]
  exact Set.mem_image_of_mem _ a

theorem core (a : read u x ∈ convexHull ℝ (Lock.Plate.corners r.rim)) :
    atCorner r.origin (unit u)⁻¹ x ∈ convexHull ℝ (Lock.Plate.corners r.centered) :=
  r.inside a

theorem stamp {T : Pose} {L : ℝ} (a : Cover L T (read u x) (Lock.Plate.corners r.rim)) :
    Cover L T (atCorner r.origin (unit u)⁻¹ x) (Lock.Plate.corners r.centered) := by
  have e (y : V2) : embed T (atCorner r.origin (unit u)⁻¹ x) (Fabric.factor L) y =
      r.move (embed T (read u x) (Fabric.factor L) y) := by
    simp only [move,embed,atCorner,Lattice.read,add_assoc]
  have k (y : V2) (g : y ∈ embed T (read u x) (Fabric.factor L) ⁻¹' convexHull ℝ (Lock.Plate.corners r.rim)) :
      y ∈ embed T (atCorner r.origin (unit u)⁻¹ x) (Fabric.factor L) ⁻¹'
        convexHull ℝ (Lock.Plate.corners r.centered) := by
    rw [Set.mem_preimage,e]
    exact r.inside g
  refine ⟨⟨k _ a.slim.left,k _ a.slim.knee,k _ a.slim.zero,k _ a.slim.right,k _ a.slim.high⟩,?_⟩
  have m : embed T (atCorner r.origin (unit u)⁻¹ x) (Fabric.factor L) ⁻¹' Lock.Plate.corners r.centered =
      embed T (read u x) (Fabric.factor L) ⁻¹' Lock.Plate.corners r.rim := by
    ext y
    rw [Set.mem_preimage,e,r.range,Set.mem_preimage]
    constructor
    · rintro ⟨v,hv,g⟩
      rw [← (show v = embed T (read u x) (Fabric.factor L) y from add_left_cancel g)]
      exact hv
    exact Set.mem_image_of_mem _
  rw [m]
  exact a.roof

end Raw
end VertexDecision.Universal.Device
