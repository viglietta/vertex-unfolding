import VertexDecision.LowFrame
import VertexDecision.CornerArcs

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Plane Cell Compass

variable {U K R : Type} {A : Pins U K R}
variable {X : A.Bottom → V2} (G : A.Drawing X)

theorem same_corner {x y : R} (e : A.point (A.along x) = A.point (A.along y)) :
    x = y ∨ A.plates.twin x = y := by
  by_cases h : x = y
  · exact .inl h
  · exact .inr (A.along.injective ((A.plates.next_twin x).trans
      (A.plates.flip (A.along.injective.ne h) e)))

theorem pin_at (x : R) : A.point (A.along (A.plates.twin x)) = A.point (A.along x) :=
  (congrArg A.point (A.plates.next_twin x)).trans (A.plates.hop_point x)

def inputRay (X : A.Bottom → V2) (x : R) :=
  unit (A.site X x - A.site X (A.along x))

def outputRay (X : A.Bottom → V2) (x : R) :=
  unit (A.site X (A.along (A.along x)) - A.site X (A.along x))

def exitRay (X : A.Bottom → V2) (x : R) := outputRay (A := A) X (A.plates.twin x)

namespace Drawing
include G

theorem bend (x : R) :
    0 < det (A.site X (A.along (A.along x)) - A.site X (A.along x))
      (A.site X x - A.site X (A.along x)) := by
  have e := G.side x (A.along (A.along x)) ((A.stays _).trans (A.stays _)).symm
    (A.long _) (A.plates.next_ne _)
  rw [Cell.rotate] at e
  exact e

theorem apart (x : R) : A.site X x ≠ A.site X (A.along x) := by
  intro e
  have t := G.bend x
  rw [e,sub_self] at t
  simp [det] at t

theorem injective : Function.Injective X := by
  have within (x y : R) (e : A.owner x = A.owner y) (h : A.site X x = A.site X y) : x = y := by
    by_contra ne
    have nn : y ≠ A.along x := fun eq => G.apart x (eq ▸ h)
    exact (Compass.right_ne (G.side x y e (Ne.symm ne) nn)) h
  intro b d h
  obtain ⟨x,rfl⟩ := A.point_onto b
  obtain ⟨y,rfl⟩ := A.point_onto d
  by_cases e : A.owner x = A.owner y
  · exact congrArg _ (within x y e h)
  obtain ⟨n,c,m,k⟩ := G.separate _ _ e
  obtain ⟨hp,hq⟩ := m (A.point x) (A.plates.seen x)
  obtain ⟨hl,hr⟩ := k (A.point y) (A.plates.seen y)
  rw [h] at hp hq
  have eq : dot2 n (X (A.point y)) = c := by linarith
  exact A.plates.proper _ _ _ _ e (A.plates.seen x) (hq eq) (hr eq) (A.plates.seen y)

theorem ray_data (x : R) :
    sq2 (inputRay (A := A) X x) = 1 ∧ sq2 (outputRay (A := A) X x) = 1 ∧
    0 < det (outputRay (A := A) X x) (inputRay (A := A) X x) := by
  let a := A.site X x - A.site X (A.along x)
  let b := A.site X (A.along (A.along x)) - A.site X (A.along x)
  have u : a ≠ 0 := sub_ne_zero.mpr (G.apart x)
  have v : b ≠ 0 := sub_ne_zero.mpr (G.apart _).symm
  refine ⟨normalized u,normalized v,?_⟩
  have h : det (unit b) (unit a) =
      (Real.sqrt (sq2 b))⁻¹ * (Real.sqrt (sq2 a))⁻¹ * det b a := by
    simp [unit,det]
    ring
  rw [show outputRay (A := A) X x = unit b from rfl,
    show inputRay (A := A) X x = unit a from rfl,h]
  exact mul_pos (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (pos v)))
    (inv_pos.mpr (Real.sqrt_pos.mpr (pos u)))) (G.bend x)

theorem junction (x y : R) (ne : x ≠ y) (j : A.point (A.along x) = A.point (A.along y)) :
    Sector (inputRay (A := A) X x) (outputRay (A := A) X y)
      (inputRay (A := A) X y) (outputRay (A := A) X x) := by
  have own : A.owner x ≠ A.owner y := by
    intro e
    exact ne (A.along.injective (A.plates.unique _ _
      ((A.stays x).trans (e.trans (A.stays y).symm)) j))
  obtain ⟨n,c,m,k⟩ := G.separate _ _ own
  have p : A.plates.uses (A.owner x) (A.point (A.along x)) := A.plates.next_use x
  have q : A.plates.uses (A.owner y) (A.point (A.along y)) := A.plates.next_use y
  have eq : dot2 n (X (A.point (A.along x))) = c := by
    have a := (m _ p).1
    have b := (k _ q).1
    change dot2 n (X (A.point (A.along y))) - c ≤ 0 at b
    rw [← j] at b
    linarith
  have positive (b : A.Bottom) (u : A.plates.uses (A.owner x) b)
      (d : b ≠ A.point (A.along x)) :
      0 < dot2 n (unit (X b - X (A.point (A.along x)))) := by
    have t : 0 < dot2 n (X b) - c := lt_of_le_of_ne (m _ u).1 (fun h =>
      d (A.plates.proper _ _ _ _ own u ((m _ u).2 (sub_eq_zero.mp h.symm)) p (j.symm ▸ q)))
    have e (a b : V2) : dot2 n (unit (a-b)) =
        (Real.sqrt (sq2 (a-b)))⁻¹ * (dot2 n a - dot2 n b) := by simp [dot2,unit]; ring
    rw [e,eq]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (pos (sub_ne_zero.mpr (G.injective.ne d))))) t
  have negative (b : A.Bottom) (u : A.plates.uses (A.owner y) b)
      (d : b ≠ A.point (A.along y)) :
      dot2 n (unit (X b - X (A.point (A.along y)))) < 0 := by
    have t : dot2 n (X b) - c < 0 := lt_of_le_of_ne (k _ u).1 (fun h =>
      d (A.plates.proper _ _ _ _ own ((k _ u).2 (sub_eq_zero.mp h)) u (j ▸ p) q))
    have e (a b : V2) : dot2 n (unit (a-b)) =
        (Real.sqrt (sq2 (a-b)))⁻¹ * (dot2 n a - dot2 n b) := by simp [dot2,unit]; ring
    rw [e,← j,eq]
    rw [← j] at d
    exact mul_neg_of_pos_of_neg
      (inv_pos.mpr (Real.sqrt_pos.mpr (pos (sub_ne_zero.mpr (G.injective.ne d))))) t
  obtain ⟨u,v,l⟩ := G.ray_data x
  obtain ⟨g,f,r⟩ := G.ray_data y
  exact Sector.build u f g v l r
    (positive _ ⟨_,(A.stays _).trans (A.stays x),rfl⟩ (A.plates.side_ne _))
    (positive _ (A.plates.seen x) (A.plates.side_ne x).symm)
    (negative _ ⟨_,(A.stays _).trans (A.stays y),rfl⟩ (A.plates.side_ne _))
    (negative _ (A.plates.seen y) (A.plates.side_ne y).symm)

theorem arc (x : R) : Arc (inputRay (A := A) X x) (exitRay (A := A) X x) := by
  by_cases e : x = A.plates.twin x
  · rw [exitRay,← e]
    obtain ⟨u,v,l⟩ := G.ray_data x
    refine ⟨u,v,?_⟩
    intro h
    rw [h] at l
    simp [det,mul_comm] at l
  · exact (G.junction _ _ e (pin_at x).symm).first

end Drawing
end VertexDecision.Cap.Pins
