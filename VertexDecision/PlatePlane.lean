import VertexDecision.PinTilt

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Tilt
open scoped Classical

variable {U K R : Type} (A : Pins U K R) (C : R → P2) (n : U → P2)

def nominal (u : U) : Set V2 := {p | ∃ x, A.owner x = u ∧ real2 (C x) = p}

variable [Fintype K]
local notation "L" => real2 ∘ A.firstAt C
local notation "H" => real2 ∘ A.secondAt C
local notation "N" => real2 ∘ n

theorem face_range (d : ℝ) (u : U) (z : V3) :
    A.baseFace (A.solid C n d) u z ↔ ∃ p ∈ A.nominal C u, spatial A.graph L H N d u p = z := by
  constructor
  · rintro ⟨b,⟨x,h,e⟩,rfl⟩
    refine ⟨_,⟨x,h,rfl⟩,?_⟩
    change A.point x = b at e
    rw [← e,A.solid_site,show A.owner x = u from h]
  · rintro ⟨p,⟨x,h,rfl⟩,rfl⟩
    refine ⟨_,⟨x,h,rfl⟩,?_⟩
    change A.solid C n d (A.point x) = _
    rw [A.solid_site,h]

theorem plane_diff (d : ℝ) (u : U) (x y : V2) :
    spatial A.graph L H N d u x - spatial A.graph L H N d u y =
      embed d (real2 (n u)) (x-y) := by
  unfold spatial layout
  rw [Tilt.sub,A.graph.differences,difference]
  rfl

theorem solid_flat (d : ℝ) (u : U) :
    Separation.FlatFace {z | A.baseFace (A.solid C n d) u z} := by
  apply Tilt.flat (o := spatial A.graph L H N d u 0) (n := real2 (n u)) (d := d)
  intro x h
  obtain ⟨p,_,rfl⟩ := (A.face_range C n d u x).mp h
  exact ⟨p-0,A.plane_diff C n d u p 0⟩

theorem initial_difference (x y : R) (h : A.owner x = A.owner y) :
    A.site (A.view C n 0) x - A.site (A.view C n 0) y =
      shear (real2 (n (A.owner x))) (real2 (C x)-real2 (C y)) := by
  rw [site,site,A.view_site,A.view_site,← h,onPaper_start]
  rfl

theorem initial_turn (x y : R) (h : A.owner x = A.owner y) :
    Cell.turn (A.site (A.view C n 0) x) (A.site (A.view C n 0) (A.along x))
      (A.site (A.view C n 0) y) =
      (1+(real2 (n (A.owner x))).2) * Cell.turn (real2 (C x)) (real2 (C (A.along x)))
        (real2 (C y)) := by
  rw [Cell.turn,A.initial_difference C n _ _ (A.stays x),
    A.initial_difference C n _ _ h.symm,A.stays,h.symm]
  simp only [Cell.turn,Plane.det,shear]
  ring

theorem solid_width (d : ℝ) (u : U) {w : ℝ}
    (h : A.Drawing (A.view C n 0)) (wd : ExceedsWidth (A.nominal C u) w) :
    Width3 (A.baseFace (A.solid C n d) u) w := by
  obtain ⟨p,⟨x,hx,rfl⟩,_⟩ := wd (1,0) (by norm_num [sq2,dot2])
  have ha := A.stays x
  have hb := (A.stays (A.along x)).trans ha
  have t := h.side x (A.along (A.along x)) hb.symm (A.long x)
    (fun g => A.long x ((congrArg A.along (A.along.injective g)).trans (A.along.injective g)))
  rw [A.initial_turn C n x _ hb.symm] at t
  exact lift_width (spatial A.graph L H N d u)
    (fun p hp => (A.face_range C n d u _).mpr ⟨p,hp,rfl⟩)
    (A.plane_diff C n d u) wd ⟨x,hx,rfl⟩ ⟨A.along x,ha.trans hx,rfl⟩
    ⟨A.along (A.along x),hb.trans hx,rfl⟩ (right_ne_zero_of_mul t.ne')

end VertexDecision.Cap.Pins
