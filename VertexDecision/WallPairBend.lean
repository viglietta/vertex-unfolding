import VertexDecision.CoreFaces

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Slice Plates WallLine Outline Filter _root_.Topology
open scoped Classical

variable {U K R : Type} {A : Pins U K R} [Fintype R] {D : A.Parameters}
variable {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
variable {δ : ℝ → ℝ} {w : U → ℝ} {ε h r d : ℝ}
set_option synthInstance.maxSize 16384
variable {v : Apex A} {T : A.Tile} {sel : Nonroot T → Fin 3}
variable {order : Ordinary A.WallIndex sel → Bool} {C : Cladding A.WallIndex sel}
variable [Fintype K] [Fintype U]

variable (g : D.Built X pos δ w ε) (k : D.Aligned X pos ε d)
variable (u : A.Upright (X d) (pos d) (δ d) w)
variable (m : D.Attached X pos δ h r d v)
variable (bend : A.Folded (X d) (pos d) D.H (D.low X pos d))
local notation "W" => faceWall order (pos d) v C
local notation "Uses" => A.plan.coreUses A.plates.special sel order A.foundation A.tile_count
local notation "Wall" => fun j => (Sum.inr (wallIndex A.plates.special sel j) : CoreF U A.WallIndex sel)
local notation "Node" => CoreV (Belt R) A.WallIndex A.Bottom sel

set_option maxHeartbeats 800000

include g k u m bend in
theorem Attached.wall_pair {j l : Option A.WallIndex} {x y : Node}
    (ne : j ≠ l) (diff : x ≠ y) (a : Uses (Wall j) x) (b : Uses (Wall j) y)
    (p : Uses (Wall l) x) (q : Uses (Wall l) y) :
    Across (W j) (W l) ∨ Across (W l) (W j) := by
  have adj {t : Vertex (Belt R) A.WallIndex sel}
      (jtop : Uses (Wall j) (.inl t)) (ltop : Uses (Wall l) (.inl t)) :
      j = A.plan.succ l ∨ l = A.plan.succ j := by
    rw [A.plan.uses_wall] at jtop ltop
    obtain ⟨i,e⟩ := A.plan.common_top A.plates.special sel ne jtop ltop
    rw [e,A.plan.top_ridge] at jtop ltop
    rcases jtop with rfl|h <;> rcases ltop with a|b
    · exact (ne a).elim
    · exact .inl b
    · exact .inr (a.symm.trans h)
    · exact (ne (A.plan.perm.injective (h.symm.trans b))).elim
  have next : j = A.plan.succ l ∨ l = A.plan.succ j := by
    rcases x with x|x
    · exact adj a p
    rcases y with y|y
    · exact adj b q
    rw [A.plan.uses_ground] at a b p q
    exact (ne (A.foundation.distinct j l x y (fun h => diff (congrArg Sum.inr h)) a b p q)).elim
  rcases next with rfl|rfl
  · exact .inr (m.wall_next g k u bend l)
  · exact .inl (m.wall_next g k u bend j)

end VertexDecision.Cap.Pins.Parameters
